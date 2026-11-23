"""Provider-independent NL patch schema and validation (legacy native rendering)."""
from __future__ import annotations

import json
import re
import hashlib
import uuid
from typing import Any

REQUEST_SCHEMA = 'qcp.updater-request.v1'
RESPONSE_SCHEMA = 'qcp.updater-response.v1'


def content_hash(value: Any) -> str:
    encoded = json.dumps(value, sort_keys=True, ensure_ascii=False,
                         separators=(',', ':')).encode()
    return hashlib.sha256(encoded).hexdigest()


def native_request(env: dict[str, str]) -> dict[str, Any]:
    """Snapshot one synchronous native event; no pending resources become facts."""
    if env.get('QCP_HYBRID_NL_BOUNDARY') or env.get('QCP_HYBRID_NL_BOUNDARY_FILE'):
        from hybrid_boundary_protocol import native_boundary_request
        return native_boundary_request(env)
    prompt = env.get('QCP_HYBRID_NL_UPDATE_PROMPT', '')
    if not prompt:
        raise ValueError('Native update prompt is required')
    pending = json.loads(env.get('QCP_HYBRID_NL_PENDING_FRAMES', '[]'))
    if pending != pending_frame_candidates(prompt):
        raise ValueError('Native pending list and rendered prompt disagree')
    payload = {
        'kind': 'step',
        'analysis_id': env.get('QCP_UPDATER_ANALYSIS_ID', ''),
        'source_sha256': env.get('QCP_UPDATER_SOURCE_SHA256', ''),
        'engine_sha256': env.get('QCP_UPDATER_ENGINE_SHA256', ''),
        'policy': env.get('QCP_HYBRID_UPDATE_POLICY', 'step'),
        'pending_mode': env.get('QCP_HYBRID_PENDING_MODE', 'off'),
        'path_id': env.get('QCP_HYBRID_NL_PATH_ID', ''),
        'source_file': env.get('QCP_HYBRID_NL_EVENT_FILE', ''),
        'source_line': int(env.get('QCP_HYBRID_NL_EVENT_LINE', '0')),
        'trigger': env.get('QCP_HYBRID_NL_TRIGGER', ''),
        'input_nl': env.get('QCP_HYBRID_NL_STATE', ''),
        'pre': env.get('QCP_HYBRID_NL_PRE', ''),
        'symbolic_post': env.get('QCP_HYBRID_NL_SYMBOLIC', ''),
        'pending': pending,
        'prompt': prompt,
    }
    if env.get('QCP_UPDATER_TASK_ID'):
        payload['task_id']=env['QCP_UPDATER_TASK_ID']
    if env.get('QCP_UPDATER_INPUT_SNAPSHOT_SHA256'):
        payload['input_snapshot_sha256']=env['QCP_UPDATER_INPUT_SNAPSHOT_SHA256']
    if env.get('QCP_HYBRID_NL_FRAGMENT'):
        trace=json.loads(env['QCP_HYBRID_NL_FRAGMENT'])
        payload['kind']='block' if trace.get('schema')=='qcp.symbolic-block.v1' else 'fragment'
        payload[payload['kind']]=trace
    request = {'schema': REQUEST_SCHEMA, 'request_id': uuid.uuid4().hex,
               'input_sha256': content_hash(payload), 'payload': payload}
    validate_request(request)
    return request


def validate_request(request: Any) -> dict[str, Any]:
    if isinstance(request, dict) and request.get('schema') == 'qcp.updater-boundary-request.v1':
        from hybrid_boundary_protocol import validate_boundary_request
        return validate_boundary_request(request)
    if not isinstance(request, dict) or set(request) != {'schema', 'request_id', 'input_sha256', 'payload'}:
        raise ValueError('Invalid updater request envelope')
    if request['schema'] != REQUEST_SCHEMA or not isinstance(request['request_id'], str) or not re.fullmatch(r'[0-9a-f]{32}', request['request_id']):
        raise ValueError('Unsupported updater request schema or request ID')
    payload = request['payload']
    fields = {'kind', 'analysis_id', 'source_sha256', 'engine_sha256', 'policy',
              'path_id', 'source_file', 'source_line', 'trigger', 'input_nl',
              'pre', 'symbolic_post', 'pending', 'prompt'}
    # Captured request-v1 records predate pending_mode and historically ran
    # with PendingFrame enabled.  Validate those bytes under that legacy
    # interpretation without inserting a field or changing their digest.
    legacy_pending_mode = isinstance(payload, dict) and 'pending_mode' not in payload
    if not legacy_pending_mode:
        fields = fields | {'pending_mode'}
    if isinstance(payload,dict) and 'input_snapshot_sha256' in payload:
        fields=fields | {'input_snapshot_sha256'}
    if isinstance(payload,dict) and 'task_id' in payload:
        fields=fields | {'task_id'}
        if not isinstance(payload['task_id'],str) or not re.fullmatch(r'[A-Za-z0-9_.-]{1,127}',payload['task_id']):
            raise ValueError('Invalid native task namespace')
    if isinstance(payload, dict) and 'allow_branch_closure' in payload:
        fields = fields | {'allow_branch_closure'}
        if payload['allow_branch_closure'] is not True or payload.get('policy') != 'boundary':
            raise ValueError('Invalid branch closure capability')
    if isinstance(payload,dict) and payload.get('kind')=='fragment':
        fields=fields | {'fragment'}
    if isinstance(payload,dict) and payload.get('kind')=='block':
        fields=fields | {'block'}
    if not isinstance(payload, dict) or set(payload) != fields or payload.get('kind') not in {'step','fragment','block'}:
        raise ValueError('Expected a native step or fragment payload')
    if any(not isinstance(payload[k], str) for k in fields - {
            'source_line', 'pending', 'fragment', 'block', 'allow_branch_closure'}):
        raise ValueError('Updater payload text fields must be strings')
    if type(payload['source_line']) is not int or payload['source_line'] < 0:
        raise ValueError('Invalid updater source line')
    effective_pending_mode = payload.get('pending_mode', 'on')
    if effective_pending_mode not in {'off', 'on'}:
        raise ValueError('Invalid resource pending mode')
    if effective_pending_mode == 'off' and payload['pending']:
        raise ValueError('Resource pending candidates are disabled in off mode')
    for key in fields & {'source_sha256','engine_sha256','input_snapshot_sha256'}:
        if payload[key] and not re.fullmatch(r'[0-9a-f]{64}', payload[key]):
            raise ValueError('Invalid '+key)
    if request['input_sha256'] != content_hash(payload):
        raise ValueError('Updater request input digest mismatch')
    if payload.get('pending') != pending_frame_candidates(payload['prompt']):
        raise ValueError('Pending context does not match native rendering')
    for candidate in payload['pending']:
        if isinstance(candidate,dict) and candidate.get('read_prefix') is not None:
            validate_read_prefix(candidate,payload)
    if payload['kind']=='fragment':
        validate_fragment(payload)
    if payload['kind']=='block':
        from hybrid_boundary_protocol import validate_block
        validate_block(payload)
    return request


def validate_read_prefix(candidate,payload):
    prefix=candidate['read_prefix'];frozen=candidate.get('frozen_pre')
    if (not isinstance(prefix,dict) or set(prefix)!={'schema','rule','code','entry','cut','depends_on'}
            or prefix['schema']!='qcp.prewrite-read-prefix.v1'
            or prefix['rule']!='PreWriteReadPrefix.assignment_read_prefix_sound'
            or not isinstance(prefix['code'],str) or not prefix['code']
            or not isinstance(prefix['entry'],dict) or not isinstance(frozen,dict)
            or prefix['cut']!=frozen
            or not isinstance(prefix['entry'].get('NL'),list)
            or any(not isinstance(n,str) for n in prefix['entry']['NL'])
            or '\n'.join(prefix['entry']['NL'])!=payload['input_nl']
            or frozen.get('NL')!=prefix['entry']['NL']
            or frozen.get('path_id')!=payload['path_id']
            or prefix['entry'].get('path_id')!=payload['path_id']
            or not isinstance(prefix['depends_on'],list)
            or any(not isinstance(d,str) or not re.fullmatch(r'[BO][0-9a-f]{16}',d)
                   for d in prefix['depends_on'])
            or len(set(prefix['depends_on']))!=len(prefix['depends_on'])
            or any(candidate.get(k,'')!=payload.get(k,'') for k in
                   ['source_sha256','engine_sha256','input_snapshot_sha256'])):
        raise ValueError('Invalid original pre-write read-prefix evidence')
    # The executor constructs this immutable evidence before the write. This
    # structural binding cannot prove C semantics or authorize restoration.
    return prefix['entry']


def validate_fragment(payload):
    fragment=payload['fragment']
    if (not isinstance(fragment,dict) or set(fragment)!={'schema','entry','events'}
            or fragment['schema'] not in {'qcp.symbolic-fragment.v1','qcp.symbolic-fragment.v2'}
            or not isinstance(fragment['entry'],dict)
            or not isinstance(fragment['events'],list) or not 1<=len(fragment['events'])<=8):
        raise ValueError('Invalid symbolic fragment')
    version2=fragment['schema']=='qcp.symbolic-fragment.v2'
    if version2 and (fragment['entry'].get('PENDING_HEAP')!=[]
                    or fragment['entry'].get('PENDING_EFFECTS')!=[]):
        raise ValueError('Fragment entry requires a refreshed pending/effect frontier')
    entry_nl=fragment['entry'].get('NL')
    if (not isinstance(entry_nl,list) or any(not isinstance(n,str) for n in entry_nl)
            or '\n'.join(entry_nl)!=payload['input_nl']):
        raise ValueError('Fragment entry NL does not match the effective input')
    rendered=_update_prompt_part(payload['prompt'],
        'Ordered symbolic fragment (trusted execution events):', '\nOnly entry.NL')
    if not rendered or json.loads(rendered)!=fragment:
        raise ValueError('Fragment context does not match native rendering')
    fields={'index','code','file','line','column','admission','pre_nl_current','post_nl_current','pre','post'}
    if version2:fields.add('state_version')
    previous=fragment['entry']; candidates=None; previous_version=0; all_effects=set()
    for index,event in enumerate(fragment['events']):
        admissions={'owned-local-concrete-int32'}
        if version2:
            admissions.add('owned-cell-concrete-int32')
            admissions.add('owned-bounded-symbolic-int32')
            if index==0:admissions.add('initial-write-valid-input')
        if (not isinstance(event,dict) or set(event)!=fields
                or type(event['index']) is not int or event['index']!=index
                or event['admission'] not in admissions
                or event['pre_nl_current'] is not (index==0)
                or event['post_nl_current'] is not False
                or not isinstance(event['pre'],dict) or not isinstance(event['post'],dict)
                or not isinstance(event['code'],str) or not event['code']
                or type(event['line']) is not int or event['line']<1
                or type(event['column']) is not int or event['column']<0
                or not isinstance(event['file'],str)):
            raise ValueError('Invalid ordered fragment event')
        if event['post'].get('NL') or (index and event['pre'].get('NL')):
            raise ValueError('Intermediate NL is not a current fragment premise')
        if event['pre']!=previous:
            raise ValueError('Fragment event chain does not match the preceding snapshot')
        previous=event['post']
        if event['pre'].get('path_id')!=payload['path_id'] or previous.get('path_id')!=payload['path_id']:
            raise ValueError('Foreign fragment path')
        if version2:
            state_version=event['state_version']
            if (not isinstance(state_version,str) or not re.fullmatch(r'[1-9][0-9]*',state_version)
                    or int(state_version)<=previous_version):
                raise ValueError('Invalid fragment state version')
            previous_version=int(state_version)
            pending=previous.get('PENDING_HEAP');effects=previous.get('PENDING_EFFECTS')
            if (not isinstance(pending,list) or not isinstance(effects,list)
                    or any(not isinstance(effect,str) for effect in effects)
                    or not all_effects<=set(effects)):
                raise ValueError('Fragment pending/effect snapshot is missing')
            all_effects=set(effects)
            seen={}
            for candidate in pending:
                if (not isinstance(candidate,dict) or set(candidate)!={'id','origin','resource','effects',
                        'available','origin_state_version','origin_path','path_id'}
                        or not isinstance(candidate['id'],str) or not candidate['id'] or candidate['id'] in seen
                        or candidate['origin'] not in {'H','H?'} or candidate['available'] is not False
                        or candidate['origin_state_version']!=fragment['events'][0]['state_version']
                        or candidate['origin_path']!=payload['path_id'] or candidate['path_id']!=payload['path_id']
                        or not isinstance(candidate['resource'],str)
                        or not isinstance(candidate['effects'],list)
                        or any(not isinstance(effect,str) for effect in candidate['effects'])
                        or not set(effects)<=set(candidate['effects'])):
                    raise ValueError('Invalid quarantined fragment candidate')
                ident=candidate['id']
                if candidates is not None:
                    old=candidates.get(ident)
                    if (old is None or any(old[k]!=candidate[k] for k in
                            ['origin','resource','origin_state_version','origin_path','path_id'])
                            or not set(old['effects'])<=set(candidate['effects'])):
                        raise ValueError('New, resurrected or rebound fragment candidate')
                seen[ident]=candidate
            candidates=seen
    if not version2:
        if payload['pending']:
            raise ValueError('This fragment admission does not support delayed pending restoration')
        return
    if (not isinstance(payload['pending'],list) or any(not isinstance(p,dict)
            or not isinstance(p.get('id'),str) for p in payload['pending'])):
        raise ValueError('Invalid final fragment pending list')
    final={p['id']:p for p in payload['pending']}
    if len(final)!=len(payload['pending']) or final.keys()!=candidates.keys():
        raise ValueError('Final pending decisions do not match the fragment frontier')
    original={k:v for k,v in fragment['entry'].items() if k not in {'PENDING_HEAP','PENDING_EFFECTS'}}
    for ident,candidate in candidates.items():
        pending=final[ident]
        frozen=pending.get('frozen_pre')
        prefix=pending.get('read_prefix')
        if prefix is not None:
            if validate_read_prefix(pending,payload)!=original:
                raise ValueError('Invalid original pre-write read-prefix evidence')
            frozen=prefix['entry']
        if (any(pending.get(k)!=candidate[k] for k in ['origin','resource','effects',
                'origin_state_version','origin_path','path_id']) or frozen!=original
                or pending.get('source_sha256')!=payload['source_sha256']
                or pending.get('engine_sha256')!=payload['engine_sha256']
                or pending.get('input_snapshot_sha256','')!=payload.get('input_snapshot_sha256','')):
            raise ValueError('Final pending origin or frozen evidence changed')


def response_for(request: dict[str, Any], patch: Any) -> dict[str, Any]:
    validate_request(request)
    if request['schema'] == 'qcp.updater-boundary-request.v1':
        from hybrid_boundary_protocol import RESPONSE_SCHEMA as schema, validate_boundary_patch
        return {'schema': schema, 'request_id': request['request_id'],
                'input_sha256': request['input_sha256'], 'patch': validate_boundary_patch(request, patch)}
    return {'schema': RESPONSE_SCHEMA, 'request_id': request['request_id'],
            'input_sha256': request['input_sha256'],
            'patch': validate_nl_updates(patch, request['payload']['prompt'])}


def validate_response(request: dict[str, Any], response: Any) -> dict[str, Any]:
    validate_request(request)
    if request['schema'] == 'qcp.updater-boundary-request.v1':
        from hybrid_boundary_protocol import RESPONSE_SCHEMA as schema, validate_boundary_patch
        if (not isinstance(response, dict) or set(response) != {'schema', 'request_id', 'input_sha256', 'patch'}
                or response['schema'] != schema or response['request_id'] != request['request_id']
                or response['input_sha256'] != request['input_sha256']):
            raise ValueError('Boundary response does not match its request')
        return validate_boundary_patch(request, response['patch'])
    if not isinstance(response, dict) or set(response) != {'schema', 'request_id', 'input_sha256', 'patch'}:
        raise ValueError('Invalid updater response envelope')
    if (response['schema'] != RESPONSE_SCHEMA or response['request_id'] != request['request_id']
            or response['input_sha256'] != request['input_sha256']):
        raise ValueError('Stale or foreign updater response')
    return validate_nl_updates(response['patch'], request['payload']['prompt'])

NL_TEXT_SCHEMA: dict[str, Any] = {
    "type": "string", "minLength": 1, "maxLength": 1024,
    "pattern": r"^[^\[\u0000-\u001f][^\u0000-\u001f]*$",
    "description": ("Plain one-line clause, without leading [provenance] labels "
                    "or NL(...) wrappers; at most 1024 UTF-8 bytes. "
                    "Keep all still-valid facts. Runtime validation remains required."),
}

UPDATE_DELTA_SCHEMA: dict[str, Any] = {
    "type": "object",
    "properties": {
        "updates": {
            "type": "array",
            "items": {
                "type": "object",
                "properties": {
                    "slot": {"type": "integer", "minimum": 1, "maximum": 128},
                    "text": dict(NL_TEXT_SCHEMA),
                },
                "required": ["slot", "text"],
                "additionalProperties": False,
            },
            "maxItems": 128,
        },
        "delete": {"type": "array", "items": {"type": "integer", "minimum": 1, "maximum": 128}, "maxItems": 128},
        "add": {"type": "array", "items": dict(NL_TEXT_SCHEMA), "maxItems": 128},
        "frame_decisions": {
            "type": "array", "maxItems": 128,
            "items": {"type": "object", "properties": {
                "id": {"type": "string", "pattern": "^PF[0-9]+$", "maxLength": 39},
                "relation": {"type": "string", "enum": ["disjoint", "overlap", "unknown"]},
            }, "required": ["id", "relation"], "additionalProperties": False},
        },
    },
    # Structured Outputs strict mode requires every declared property here.
    # The response validator still accepts legacy patches without frame decisions.
    "required": ["updates", "delete", "add", "frame_decisions"],
    "additionalProperties": False,
}

def inline_nl_slots(prompt: str) -> dict[int, str]:
    post = _update_prompt_part(
        prompt, "Computed symbolic post-state:", "Return exactly one JSON object"
    )
    return {
        int(match.group(2)): match.group(1) if match.group(3) else match.group(1)[:-1]
        for match in re.finditer(
            r'^  \[[^\]\n]+\] (.*) /\* (?:To be updated: slot |slot )(\d+)'
            r'(?:: (?:to be updated|update if needed|fixed this step))? \*/( \])?$',
            post, re.MULTILINE,
        )
        if match.group(3) or match.group(1).endswith(';')
    }

def nl_slot_count(prompt: str) -> int:
    slots = inline_nl_slots(prompt)
    if slots:
        return len(slots)
    # Older recorded prompts used a separate placeholder list.
    return len(re.findall(r'NL\("\?"\) /\* slot \d+ \*/', prompt))

def pending_frame_candidates(prompt: str) -> list[dict[str, Any]]:
    text = _update_prompt_part(prompt,
        "Pending frame candidates (quarantined, not POST facts):",
        "End pending frame candidates.")
    if not text:
        return []
    candidates = json.loads(text)
    if not isinstance(candidates, list) or len(candidates) > 128:
        raise ValueError("Invalid pending frame context")
    return candidates

def validate_nl_updates(
    value: dict[str, Any] | None, prompt: str
) -> dict[str, list[Any]]:
    """Validate an atomic, path-local sparse patch; omitted slots are unchanged."""
    if not isinstance(value, dict) or "updates" not in value or set(value) - {"updates", "delete", "add", "frame_decisions"}:
        raise ValueError("NL updater must return updates, delete and add arrays")
    count = nl_slot_count(prompt)
    updates = value["updates"]
    if count > 128 or not isinstance(updates, list) or len(updates) > count:
        raise ValueError(f"NL updater must return at most {count} slot updates")
    seen: set[int] = set()
    for update in updates:
        if not isinstance(update, dict) or set(update) != {"slot", "text"}:
            raise ValueError("Each NL update must contain exactly slot and text")
        slot, fact = update["slot"], update["text"]
        if type(slot) is not int or not 1 <= slot <= count or slot in seen:
            raise ValueError(f"NL update slots must be unique integers in 1..{count}")
        seen.add(slot)
        if (not isinstance(fact, str) or not fact.strip()
                or len(fact.encode("utf-8")) > 1024
                or any(ord(char) < 32 for char in fact) or fact.startswith(("NL(", "["))):
            raise ValueError("NL updates must contain nonempty one-line text (at most 1024 UTF-8 bytes), without NL(...) wrappers")
    deleted, added = value.get("delete", []), value.get("add", [])
    if not isinstance(deleted, list) or len(deleted) > count:
        raise ValueError("delete must list existing slots")
    for slot in deleted:
        if type(slot) is not int or not 1 <= slot <= count or slot in seen:
            raise ValueError("A slot may be updated or deleted once, not both")
        seen.add(slot)
    if not isinstance(added, list) or len(added) > 128 or count - len(deleted) + len(added) > 128:
        raise ValueError("The resulting NL state must contain at most 128 clauses")
    for fact in added:
        if (not isinstance(fact, str) or not fact.strip()
                or len(fact.encode("utf-8")) > 1024
                or any(ord(char) < 32 for char in fact) or fact.startswith(("NL(", "["))):
            raise ValueError("Added NL must be nonempty one-line text without wrappers or labels")
    decisions = value.get("frame_decisions", [])
    known = {candidate["id"] for candidate in pending_frame_candidates(prompt)}
    if not isinstance(decisions, list) or len(decisions) > 128:
        raise ValueError("frame_decisions must be a bounded array")
    frame_ids: set[str] = set()
    for decision in decisions:
        if not isinstance(decision, dict) or set(decision) != {"id", "relation"}:
            raise ValueError("Each frame decision must contain exactly id and relation")
        ident, relation = decision["id"], decision["relation"]
        if (not isinstance(ident, str) or ident not in known or ident in frame_ids
                or relation not in ("disjoint", "overlap", "unknown")):
            raise ValueError("Frame decisions require unique IDs from this path's pending list and a valid relation")
        frame_ids.add(ident)
    # Models sometimes repeat an unchanged slot despite the sparse instruction.
    # Remove exact-text no-ops only after validating the complete patch.
    pre = _update_prompt_part(
        prompt, "NL update slots (carried NL plus current annotation):",
        "Natural-language post-state (your task):"
    )
    if not pre:  # Compatibility with recorded prompts using the old slot layout.
        pre = _update_prompt_part(
            prompt, "Current statement pre-state:", "Current statement (executor view):"
        )
    current = inline_nl_slots(prompt) or {
        int(match.group(1)): json.loads(match.group(2))
        for match in re.finditer(
            r'^\s*(\d+)\.\s+NL\(("(?:[^"\\]|\\.)*")\)', pre, re.MULTILINE
        )
    }
    result = {"updates": [update for update in updates
                          if current.get(update["slot"]) != update["text"]]}
    # Accept old updates-only fixtures; model schemas request all three arrays.
    if "delete" in value: result["delete"] = deleted
    if "add" in value: result["add"] = added
    if "frame_decisions" in value: result["frame_decisions"] = decisions
    post = _update_prompt_part(prompt, "Computed symbolic post-state:", "Return exactly one JSON object")
    fixed = {int(slot) for slot in re.findall(r'/\* slot (\d+): fixed this step \*/', post)}
    if fixed.intersection(deleted) or any(u["slot"] in fixed for u in result["updates"]):
        raise ValueError("Current Inv clauses are fixed for this update")
    return result

def _update_prompt_part(prompt: str, start: str, end: str) -> str:
    begin = prompt.find(start)
    if begin < 0:
        return ""
    begin += len(start)
    finish = prompt.find(end, begin)
    if finish < 0:
        alternatives = [
            prompt.find(marker, begin)
            for marker in (
                "Authoritative symbolic post-state:",
                "Symbolic facts now",
                "Natural-language state before:",
                "Return exactly one JSON object",
            )
        ]
        alternatives = [position for position in alternatives if position >= 0]
        finish = min(alternatives) if alternatives else prompt.find("\n\n", begin)
    return prompt[begin : finish if finish >= 0 else None].strip()

UPDATE_SYSTEM_PROMPT = """Update the NL state after the current event; do not execute later code.
Judge the supplied transition promptly and concisely, preserving all required checks and evidence restrictions.

PROP, LOCAL, SEP and OPTIMISTIC_HEAP already reflect the event; NL awaits updating. LOCAL maps variables to stack addresses; SEP's store(address, value, type) gives their values. OPTIMISTIC_HEAP and provisional bridge facts remain conditional and do not imply mutual separation. Absence from a displayed heap records missing representation or permission evidence, not an executed free or consumption. Describe actual deallocation or consumption only from the executed effect or explicit selected contract and its footprint; do not extend that footprint to an unaffected caller resource. If only the abstract permission was forgotten or remains unproved, say that instead of asserting that the underlying resource was consumed.

Use only the active path's displayed bindings and constraints when describing a branch. Resolve each current local through LOCAL and its SEP store, then check the resulting value against PROP. A nullness or guard claim contradicted by those facts must not appear in the new NL. Code inside a source conditional is not evidence that this path executed it; do not summarize a sibling branch as this path's history. At a join, keep each alternative's own facts.

Interpret each callee contract in its supplied call environment: formal parameters, With variables, return value and entry/old refer to that call instance. A later assignment to a same-named caller variable does not change an earlier call binding.

Initial Require and earlier invariant checkpoints are historical snapshots, not extra current POST premises. The transition PRE, or a fragment's declared entry, supplies the transition hypotheses with their original bindings. After a mutation, re-evaluate every relational or descriptive claim whose dependencies changed: an earlier true branch test need not still hold. Keep a past fact only with explicit past/entry wording and its original values; do not describe it as a current property. Update the whole affected clause, not only the sentence that mentions the assigned variable. Never revive consumed, freed or overwritten resources from a historical snapshot.

Labels such as [function-pre], [assert] and [loop-invariant] indicate where clauses come from, not when they hold, whether they hold, or whether they are fixed. Keep slots marked "fixed this step" unchanged; other clauses may be updated or deleted. Preserve facts that still hold; add facts established by this event.

Account for every independent fact in each input clause before replacing it. Transform affected facts through the executed event and keep supported unaffected facts explicit as CURRENT facts. Do not replace a rich state description with only the last assignment, or move a still-current fact into a call-return or before-write history. For a write through a pointer, check the header fields, pointer/value bindings, initialized prefix, and unaffected resource footprints separately against the original PRE and actual write footprint; an unchanged fact must not be dropped merely because another part of its clause changed. Do not infer that an entire prefix is preserved or extended unless the original bindings and executed write justify it.

Pending frame candidates are quarantined resources, absent from POST. Judge each against ALL listed consumption/write effects using the original PRE and executed event. Return frame_decisions entries {"id":"PF...","relation":"disjoint"|"overlap"|"unknown"}. Only state disjoint when PRE establishes the displayed required_fact; use unknown when a footprint or justification is missing. Do not assume pending candidates as POST facts, or use your new NL to justify their own retention. The verifier creates a separate frozen-PRE VC before conditional restoration. Overlap, unknown and omitted IDs are forgotten. Never invent an ID.

Preserving a justified NL fact and restoring a quarantined native resource are separate obligations. A current NL fact needs its own derivation from the valid transition input and executed events; a missing symbolic POST resource is not by itself a reason to erase such a fact. Conversely, the presence of an input NL clause or your replacement does not discharge a frame obligation. If the original input and effects do not justify a current relation, do not assert it, force disjointness, or copy the historical resource back into POST.

Return only JSON with arrays "updates", "delete", "add" and "frame_decisions". Updates contain {"slot": integer, "text": "complete replacement"}; delete lists slot numbers; add lists new clauses. Use the displayed slot numbers and plain one-line text without labels or slot comments. Each replacement or added clause must fit within 1024 UTF-8 bytes, not 1024 characters; non-ASCII characters can use multiple bytes. Keep clauses concise and complete with room below that limit; do not truncate a sentence or discard still-valid facts to fit. Omit unchanged clauses; return four empty arrays when nothing changes."""

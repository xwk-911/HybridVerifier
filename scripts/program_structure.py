"""Control reachability over a complete native PSTree inventory.

The graph overapproximates branch feasibility. A slice is structural planning
evidence, not execution or a claim that an invariant/callee body was proved.
"""
from __future__ import annotations

from collections import defaultdict, deque
from pathlib import Path

from hybrid_update_protocol import content_hash

KINDS = {'virtual', 'normal', 'if', 'while', 'for', 'do_while', 'switch',
         'case', 'default', 'block_begin', 'block_end', 'goto', 'label',
         'break', 'continue', 'return'}
LOOPS = {'while', 'for', 'do_while'}


class ControlGraph:
    def __init__(self, function):
        if not isinstance(function, dict) or function.get('complete') is not True:
            raise ValueError('A complete native function structure is required')
        self.function = function
        self.nodes = {}
        for node in function['nodes']:
            ident = node.get('id')
            if type(ident) is not int or ident < 1 or ident in self.nodes or node.get('kind') not in KINDS:
                raise ValueError('Invalid or duplicate program structure node')
            self.nodes[ident] = node
        if function['root'] not in self.nodes:
            raise ValueError('Missing program structure root')
        self.edges = defaultdict(set)
        self.operations = {}
        self._visited = set()
        self._list(function['root'], None)
        if self._visited != self.nodes.keys():
            raise ValueError('Orphaned nodes in complete program structure')
        self.entry = self._entry(function['root'])
        self.reachable = self.walk({self.entry}, self.edges)

    @staticmethod
    def point(ident, phase):
        return f'{ident}:{phase}'

    def _node(self, ident):
        if type(ident) is not int or ident not in self.nodes:
            raise ValueError('Foreign program structure reference')
        return self.nodes[ident]

    def _entry(self, ident):
        if ident is None:
            return None
        node = self._node(ident)
        if node['kind'] in {'while', 'for'}:
            return self.point(ident, 'head')
        if node['kind'] == 'do_while':
            return self._entry(node['body'])
        return self.point(ident, 'before')

    def _edge(self, start, end):
        self.edges[start]  # Retain sink vertices for validation and export.
        if end is not None:
            self.edges[start].add(end)
            self.edges[end]

    def _operation(self, ident, role, statement):
        before, after = self.point(ident, role+'before'), self.point(ident, role+'after')
        self._edge(before, after)
        if statement is not None:
            self.operations[before] = (statement, 'before', ident, role)
            self.operations[after] = (statement, 'after', ident, role)
        return before, after

    def _transfer(self, node):
        transfer = node['transfer']
        ident, role = transfer['node'], transfer['role']
        target = self._node(ident)
        if role == 'label' and target['kind'] == 'label':
            return self._entry(ident)
        if role == 'function_return' and ident == self.function['root']:
            return self.point(ident, 'exit')
        if role == 'loop_exit' and target['kind'] in LOOPS:
            return self.point(ident, 'exit')
        if role == 'loop_continue' and target['kind'] in LOOPS:
            return self.point(ident, 'increment-before' if target['kind'] == 'for' else 'head')
        if role == 'switch_exit' and target['kind'] == 'switch':
            return self.point(ident, 'exit')
        raise ValueError('Control transfer target/role mismatch')

    def _list(self, ident, continuation, enclosing_switch=None):
        while ident is not None:
            node = self._node(ident)
            if ident in self._visited:
                raise ValueError('Cyclic or shared structural ownership')
            self._visited.add(ident)
            kind = node['kind']
            before, after = self._operation(ident, '', node['statement'])
            exit_point = self.point(ident, 'exit')
            next_point = self._entry(node['next']) if node['next'] is not None else continuation
            if kind in {'goto', 'break', 'continue', 'return'}:
                self._edge(after, self._transfer(node))
            elif kind == 'if':
                for arm in ('then', 'else'):
                    target = self._entry(node[arm]) or exit_point
                    self._edge(after, target)
                    self._list(node[arm], exit_point, enclosing_switch)
                self._edge(exit_point, next_point)
            elif kind in LOOPS:
                head = self.point(ident, 'head')
                inv_before, inv_after = self._operation(ident, 'invariant-', node.get('invariant'))
                self._edge(head, inv_before)
                self._edge(inv_after, before)
                if kind == 'for':
                    inc_before, inc_after = self._operation(ident, 'increment-', node.get('increment'))
                    self._edge(inc_after, head)
                    back = inc_before
                else:
                    back = head
                self._edge(after, self._entry(node['body']) or back)
                self._edge(after, exit_point)
                self._list(node['body'], back, enclosing_switch)
                self._edge(exit_point, next_point)
            elif kind == 'switch':
                # Dispatch enters labels, not executable code before the first
                # case. Lexical scope setup remains an execution dependency.
                labels = [n for n in self.nodes.values()
                          if n['kind'] in {'case', 'default'} and n.get('switch') == ident]
                defaults = [n['id'] for n in labels if n['kind'] == 'default']
                if defaults != ([node['default']] if node['default'] is not None else []):
                    raise ValueError('Switch default reference mismatch')
                for label in labels:
                    self._edge(after, self._entry(label['id']))
                if not any(n['kind'] == 'default' for n in labels):
                    self._edge(after, exit_point)
                self._list(node['body'], exit_point, ident)
                self._edge(exit_point, next_point)
            elif kind in {'case', 'default', 'virtual'}:
                if kind in {'case', 'default'} and node.get('switch') != enclosing_switch:
                    raise ValueError('Case/default belongs to a different switch')
                self._edge(after, self._entry(node.get('body')) or exit_point)
                self._list(node.get('body'), exit_point, enclosing_switch)
                self._edge(exit_point, next_point)
            else:
                self._edge(after, next_point)
            ident = node['next']

    @staticmethod
    def walk(seeds, edges):
        seen, queue = set(), deque(seeds)
        while queue:
            point = queue.popleft()
            if point in seen:
                continue
            seen.add(point)
            queue.extend(edges.get(point, ()))
        return seen

    def slice(self, source, line, position='before', column=None, cwd=None, definitions=()):
        if position not in {'before', 'after'}:
            raise ValueError('Expected before/after query position')
        source = Path(source).resolve()
        cwd = Path(cwd or Path.cwd())
        targets = set()
        for point, (statement, phase, _, _) in self.operations.items():
            loc = statement.get('start') or {}
            filename = loc.get('file')
            if not filename or phase != position or loc.get('line') != line:
                continue
            if (cwd/filename).resolve() == source and (column is None or loc.get('column') == column):
                targets.add(point)
        reverse = defaultdict(set)
        for start, ends in self.edges.items():
            for end in ends:
                reverse[end].add(start)
        required = self.walk(targets & self.reachable, reverse) & self.reachable
        dependencies = [{'kind': 'function_precondition', 'function': self.function['name'],
                         'status': 'assumed_not_proved'}]
        for ident, node in self.nodes.items():
            if node['kind'] in LOOPS and self.point(ident, 'head') in required:
                for kind in ('loop_initialization', 'loop_preservation'):
                    dependencies.append({'kind': kind, 'node': ident, 'status': 'not_generated',
                                         'invariant': node.get('invariant')})
        calls = set()
        for point in sorted(required):
            if point not in self.operations:
                continue
            statement, phase, ident, role = self.operations[point]
            if phase != 'after':
                continue  # Before a call does not assume its resulting contract.
            for call in statement.get('calls', []):
                if call.get('evaluation') == 'unevaluated':
                    continue
                key = (ident, role, call.get('callee'), content_hash(call.get('location')))
                if key in calls:
                    continue
                calls.add(key)
                for kind in ('callee_contract', 'callee_body'):
                    dependencies.append({'kind': kind, 'node': ident, 'call': call,
                        'definition_available': call.get('callee') in definitions,
                        'status': 'not_checked'})
        return {'schema': 'qcp.control-slice.v1', 'function': self.function['name'],
                'function_structure_sha256': content_hash(self.function),
                'targets': sorted(targets), 'structurally_unreachable_targets': sorted(targets-self.reachable),
                'required_points': sorted(required), 'proof_dependencies': dependencies,
                'control_coverage': 'conservative_all_branches_including_backedges',
                'execution_complete': False, 'proof_status': 'not_claimed',
                'scope': 'Structural plan only; no native suffix pruning is implied.'}


def graph_for(structure, function):
    if (structure.get('schema') != 'qcp.program-structure.v1'
            or structure.get('complete_translation_unit') is not True):
        raise ValueError('Complete native translation-unit structure required')
    matches = [f for f in structure['functions'] if f['name'] == function]
    if len(matches) != 1:
        raise ValueError('Expected exactly one definition for '+function)
    return ControlGraph(matches[0])

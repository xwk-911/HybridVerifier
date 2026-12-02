"""Locate function definitions and their interface spans without rewriting C tokens."""
from dataclasses import dataclass
import re

LEX = re.compile(r'''/\*[\s\S]*?\*/|//[^\n]*|^\s*\#[^\n]*(?:\\\n[^\n]*)*|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|\w+|[^\s]''', re.M)


@dataclass(frozen=True)
class Function:
    interface: int
    body: int
    end: int
    callees: tuple


def scan(text):
    tokens = [m for m in LEX.finditer(text) if not m[0].lstrip().startswith(("#", "/*", "//"))]
    functions = {}
    declarations = []
    braces = []
    for i, token in enumerate(tokens):
        if token[0] == ";" and not braces and i and tokens[i-1][0] == ")":
            depth = 1
            j = i-2
            while j >= 0 and depth:
                depth += (tokens[j][0] == ")") - (tokens[j][0] == "(")
                j -= 1
            if j >= 0 and re.fullmatch(r"[A-Za-z_]\w*", tokens[j][0]):
                prefix = j-1
                while prefix >= 0 and tokens[prefix][0] not in (";", "{", "}"):
                    prefix -= 1
                if not {"=", "typedef"}.intersection(t[0] for t in tokens[prefix+1:j]):
                    declarations.append((tokens[j][0], tokens[i-1].end(), token.start()))
        if token[0] == "{":
            braces.append(i)
        elif token[0] == "}":
            start = braces.pop()
            if braces or not start or tokens[start-1][0] != ")":
                continue
            parens = 1
            j = start-2
            while parens:
                parens += (tokens[j][0] == ")") - (tokens[j][0] == "(")
                j -= 1
            name = tokens[j][0]
            calls = {tokens[k][0] for k in range(start+1,i) if tokens[k+1][0] == "("}
            functions[name] = Function(tokens[start-1].end(), tokens[start].start(),
                                       token.end(), tuple(sorted(calls)))
    if braces:
        raise ValueError("Incomplete or empty C translation unit")
    return functions, declarations


def parse(text):
    functions, _ = scan(text)
    if not functions:
        raise ValueError("No function definitions")
    return functions


def external_declarations(text):
    definitions, prototypes = scan(text)
    return [(name, start, end) for name, start, end in prototypes if name not in definitions]


def annotations(fragment):
    return tuple(re.findall(r"/\*@(?:(?!\*/)[\s\S])*?\*/", fragment))


def fixed_interfaces(text, task):
    from collections import defaultdict
    expected = defaultdict(list)
    actual = defaultdict(list)
    entries = defaultdict(list)
    for item in task["fixed_contracts"]:
        if item["role"] == "external_interface":
            expected[item["function"]].extend(annotations(item["text"]))
        else:
            entries[item["function"]].extend(annotations(item["text"]))
    interfaces = contracts(text)
    for name, values in entries.items():
        if tuple(values) != annotations(interfaces[name]):
            raise ValueError("Fixed contract changed: " + name)
    for name, start, end in external_declarations(text):
        values = annotations(text[start:end])
        if not values or any(not re.search(r"\bRequire\b", a) or not re.search(r"\bEnsure\b", a) for a in values):
            raise ValueError("Missing external contract: " + name)
        actual[name].extend(values)
    if actual != expected:
        raise ValueError("Fixed external contracts changed: " + ", ".join(
            name for name in actual.keys() | expected.keys() if actual.get(name) != expected.get(name)))



def contracts(text):
    return {fn: text[f.interface:f.body].strip() for fn, f in parse(text).items()}


def call_graph(text):
    funcs = parse(text)
    return {fn: sorted((set(f.callees) & funcs.keys()) - {fn}) for fn, f in funcs.items()}


def replace_contracts(text, mapping):
    for name, f in reversed(list(parse(text).items())):
        if name in mapping:
            text = text[:f.interface] + "\n" + mapping[name] + "\n" + text[f.body:]
    return text



TOKEN = re.compile(r'''"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|/\*@|\*/|::|->|&&|\|\||==|!=|<=|>=|=>|\+\+|--|\w+|[^\s\w]''')
IDENT = re.compile(r"[A-Za-z_]\w*")


def predicate_types(source=""):
    # These built-in signatures are monomorphic. File-local Extern Coq declarations
    # also supply type evidence for eliding redundant With annotations.
    signatures = {"sll": ["Z", "list Z"], "IntArray::full": ["Z", "Z", "list Z"]}
    for block in annotations(source):
        if re.match(r"/\*@\s*Extern\s+Coq\b", block):
            for name, signature in re.findall(r"\((\w+)\s*:(?!:)\s*([\w\s>\-]+)\)", block):
                signatures[name] = [" ".join(t.split()) for t in signature.split("->")[:-1]]
    return signatures


def key(contract, signatures=None):
    blocks = annotations(contract)
    if len(blocks) > 1 and "".join(contract.split()) == "".join("".join(blocks).split()):
        return tuple(("interface", key(block, signatures)) for block in blocks)
    tokens = TOKEN.findall(contract)
    if tokens.count("With") != 1 or tokens.count("Require") != 1:
        return tuple(tokens)
    start, end = tokens.index("With") + 1, tokens.index("Require")
    if end <= start:
        return tuple(tokens)
    binders = {}
    i = start
    while i < end:
        if tokens[i] == "(":
            if i+3 >= end or tokens[i+2] != ":":
                return tuple(tokens)
            close = i+3
            depth = 1
            while close < end:
                depth += (tokens[close] == "(") - (tokens[close] == ")")
                if depth == 0:
                    break
                close += 1
            if close == end:
                return tuple(tokens)
            name, typ = tokens[i+1], " ".join(tokens[i+3:close])
            i = close+1
        else:
            name, typ = tokens[i], None
            i += 1
        if not IDENT.fullmatch(name) or name in binders:
            return tuple(tokens)
        binders[name] = typ

    body = tokens[end:]
    # Conservative fallback when a nested quantifier shadows a With binder.
    for i, tok in enumerate(body):
        if tok in {"forall", "exists", "EX", "fun", "let"}:
            group = []
            for item in body[i+1:]:
                if item in {",", "=", "Require", "Ensure", "*/"}:
                    break
                group.append(item)
            if binders.keys() & set(group):
                return tuple(tokens)

    signatures = predicate_types() if signatures is None else signatures
    inferred = {}
    for i, tok in enumerate(body[:-1]):
        if body[i+1] != "(":
            continue
        symbol = "".join(body[i-2:i+1]) if i >= 2 and body[i-1] == "::" else tok
        if symbol not in signatures:
            continue
        pos = i+2
        for typ in signatures[symbol]:
            first, depth = pos, 0
            while pos < len(body) and (depth or body[pos] not in {",", ")"}):
                depth += (body[pos] in {"(", "["}) - (body[pos] in {")", "]"})
                pos += 1
            if pos == first+1 and body[first] in binders:
                inferred.setdefault(body[first], set()).add(typ)
            if pos == len(body) or body[pos] == ")":
                break
            pos += 1
    aliases = {name: ("bound", i) for i, name in enumerate(binders)}
    types = tuple(None if inferred.get(name) == {typ} else typ for name, typ in binders.items())
    normal = tuple(aliases[tok] if (tok in aliases and body[i-1] not in {"->", ".", "::", "struct"}
                                      and body[i+1:i+2] != ["@"]) else tok
                   for i, tok in enumerate(body))
    return (*tokens[:start], ("binder_types", types), *normal)

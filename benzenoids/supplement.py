"""Read only the four text files from the original author archive. No extraction."""
from collections import Counter, defaultdict
from hashlib import sha256
import re
from zipfile import ZipFile

SHA256 = "cdb82458b869f33e57125a56809df5acac9259abec186767c65afe9264cf2a5a"


def read_graph(text):
    # This is deliberately limited to the particular [C], branch and ring syntax.
    tokens = re.findall(r'\[C\]|%\d\d|\d|[()]', text)
    if ''.join(tokens) != text:
        raise ValueError("unexpected atom or bond syntax")
    g, stack, opened, u = defaultdict(set), [], {}, None
    for t in tokens:
        if t == '[C]':
            v = len(g)
            g[v] = set()
            if u is not None:
                g[u].add(v)
                g[v].add(u)
            u = v
        elif t == '(':
            stack.append(u)
        elif t == ')':
            u = stack.pop()
        elif t in opened:
            v = opened.pop(t)
            g[v].add(u)
            g[u].add(v)
        else:
            opened[t] = u
    if opened or stack:
        raise ValueError("unclosed branch or ring")
    return dict(g)


def parse(text):
    p = Counter()
    for term in text.strip().split(" + "):
        if term.isdecimal():
            p[0] += int(term)
            continue
        match = re.fullmatch(r'(\d*)x(?:\^(\d+))?', term)
        if not match:
            raise ValueError(term)
        c, k = match.groups()
        p[int(k or 1)] += int(c or 1)
    return p


def audit(path, signatures, matchings, require):
    require(sha256(path.read_bytes()).hexdigest() == SHA256, "archive checksum")
    with ZipFile(path) as archive:
        for h, total in [(4, 7), (5, 22), (6, 82), (7, 333)]:
            data = archive.read(f"{h}rings6.asc").decode("latin1")
            entries = data.split("Molecule: ")[1:]
            require(len(entries) == total, "record count")
            for entry in entries:
                name, text = entry.splitlines()[0].split(" | SMILES: ")
                g = read_graph(text)
                published = {int(i): value for i, value in
                             re.findall(r'\[(\d+) ..\] P\(x\) = (.*)', entry)}
                computed = signatures(g)
                computed[5] = Counter({len(g)-2*k: c for k, c in enumerate(matchings(g))})
                for i, p in computed.items():
                    require(p == parse(published[i]), f"{name} P{i:02}")
            print(f"Supplement h={h}: {total} records, P03/P04/P05/P06/P13 verified")

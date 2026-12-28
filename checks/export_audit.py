"""Inspect the two saved Lean exports. No imports, compilation or proof replay.

This is an additional syntactic test for this project's lean4export 3.1.0 files.
Compare the type of HH.euclidean_transition and both type and value of every
other HH declaration in the problem. Keep the actual universe levels, constant
names, binder annotations and de Bruijn indices. Drop only local binder names.
Check the axiom records of the whole export separately. This does not type-check
expressions and does not replace the Lean and con-ron runs.
"""
import argparse
from array import array
from collections import Counter, deque
from contextlib import ExitStack
from hashlib import sha256
import json
from mmap import ACCESS_READ, mmap
from pathlib import Path
import sys

TARGET = ("HH", "euclidean_transition")
SORRY = ("sorryAx",)
ALLOWED = {("propext",), ("Classical", "choice"), ("Quot", "sound")}
BASE = ("HH", "Euclidean")


def name(n):
    return ".".join(map(str, n))


def tagged(record):
    ((key, value),) = record.items()
    return key, value


class Export:
    def __init__(self, stream, label, expected):
        self.stream = stream
        self.names = [()]
        self.levels = [("zero",)]
        self.expr = array("Q")
        self.axioms = set()
        self.project = {}
        self.counts = Counter()
        digest = sha256(stream).hexdigest()
        assert digest == expected, (label, digest, expected)
        print(label, digest)
        self.meta = json.loads(stream.readline())["meta"]
        assert self.meta["format"]["version"] == "3.1.0"
        assert self.meta["lean"]["version"] == "4.36.0"
        while True:
            here = stream.tell()
            line = stream.readline()
            if not line:
                break
            if b'"ie":' in line:
                # Index offsets only. Decode the terms in the statement on demand.
                self.expr.append(here)
                continue
            record = json.loads(line)
            if "in" in record:
                assert record.pop("in") == len(self.names)
                kind, x = tagged(record)
                leaf = x[{"str": "str", "num": "i"}[kind]]
                self.names.append(self.names[x["pre"]] + (leaf,))
            elif "il" in record:
                assert record.pop("il") == len(self.levels)
                kind, x = tagged(record)
                if kind == "param":
                    level = self.names[x]
                elif kind == "succ":
                    level = self.levels[x]
                else:
                    assert kind in {"max", "imax"}
                    level = tuple(self.levels[j] for j in x)
                self.levels.append((kind, level))
            else:
                kind, x = tagged(record)
                self.counts[kind] += 1
                if kind == "inductive":
                    # The problem introduces no inductive types. The solution
                    # may of course use its own inductives to prove the theorem.
                    if label == "Challenge.ndjson":
                        for part in ("types", "ctors", "recs"):
                            assert all(self.names[r["name"]][0] != "HH" for r in x[part])
                    continue
                assert kind in {"axiom", "def", "thm", "quot", "opaque"}
                n = self.names[x["name"]]
                if kind == "axiom":
                    assert n not in self.axioms and not x["isUnsafe"]
                    self.axioms.add(n)
                if n[0] == "HH":
                    assert n not in self.project and kind in {"def", "thm"}, (kind, n)
                    self.project[n] = (kind, x)
        print("declaration records", self.counts.total(), dict(sorted(self.counts.items())))
        print("axiom records", *sorted(map(name, self.axioms)))

    def node(self, i):
        """Local payload, ordered child indices, and optional named dependency."""
        self.stream.seek(self.expr[i])
        row = json.loads(self.stream.readline())
        assert row.pop("ie") == i
        op, x = tagged(row)
        if op == "app":
            return (op,), (x["fn"], x["arg"]), None
        if op in {"lam", "forallE"}:
            return (op, x["binderInfo"]), (x["type"], x["body"]), None
        if op == "letE":
            return (op, x["nondep"]), (x["type"], x["value"], x["body"]), None
        if op == "const":
            n = self.names[x["name"]]
            return (op, n, tuple(self.levels[j] for j in x["us"])), (), n
        if op == "proj":
            n = self.names[x["typeName"]]
            return (op, n, x["idx"]), (x["struct"],), n
        if op == "sort":
            return (op, self.levels[x]), (), None
        assert op in {"bvar", "natVal", "strVal"}, op
        return (op, x), (), None

    def header(self, n):
        kind, row = self.project[n]
        return (kind, tuple(self.names[j] for j in row["levelParams"]),
                tuple(self.names[j] for j in row["all"]), row.get("safety"))

    def term(self, n, slot):
        return self.project[n][1][slot]


def check_problem(a, b):
    assert a.meta == b.meta
    assert a.axioms == ALLOWED | {SORRY} and b.axioms == ALLOWED
    assert b.counts["axiom"] == 3 and a.counts["axiom"] == 4
    assert TARGET in a.project and a.project.keys() <= b.project.keys()
    assert a.project[TARGET][0] == "thm"
    # Follow the theorem type and all references in the problem namespace.
    paths = {TARGET: [TARGET]}
    pending = deque([TARGET])
    expressions = set()
    while pending:
        n = pending.popleft()
        assert a.header(n) == b.header(n), name(n)
        for slot in (["type"] if n == TARGET else ["type", "value"]):
            todo = [(a.term(n, slot), b.term(n, slot))]
            while todo:
                pair = todo.pop()
                if pair in expressions:
                    continue
                expressions.add(pair)
                u, xs, ref = a.node(pair[0])
                v, ys, _ = b.node(pair[1])
                assert u == v and ref != SORRY, (name(n), slot, u, v)
                todo.extend(zip(xs, ys, strict=True))
                if ref and ref[0] == "HH" and ref not in paths:
                    paths[ref] = paths[n] + [ref]
                    pending.append(ref)
    assert paths.keys() == a.project.keys(), a.project.keys() - paths.keys()
    # Confirm that the challenge proof itself is the exceptional expression.
    pending = [a.term(TARGET, "value")]
    seen = set()
    while pending:
        i = pending.pop()
        if i not in seen:
            seen.add(i)
            _, children, ref = a.node(i)
            if ref == SORRY:
                break
            pending.extend(children)
    else:
        raise ValueError("No sorryAx in the proof slot of the problem")
    print("problem HH declarations", dict(sorted(Counter(k for k, _ in a.project.values()).items())))
    print("matching target types 1  matching auxiliary types and values", len(paths)-1)
    print("expression pairs checked", len(expressions))
    print("problem proof refers to sorryAx, absent from the solution axioms")
    print("shortest HH paths through declaration types or bodies, excluding the proof slot")
    tests = ["wire", "field", "beta", "phaseIndex", "Selected", "Corner", "Located",
             "ChargeAt", "LatticeAt", "Floor", "Flowing", "HighWaves", "FluxLaw",
             "PowerLaw", "Census", "susceptibility", "UniqueBoundary"]
    extended = BASE + ("TraceControl",) in paths
    if extended:
        tests.extend(["TraceControl", "BoundedPair", "RisingPair", "BulkStatic", "UniformPlane"])
    for term in tests:
        print(" -> ".join(map(name, paths[BASE + (term,)])))
    for term in ("atom", "kinetic", "LatticeCAR", "Spectrum.CompleteGibbs",
                 "Euclidean.peierls", "Euclidean.transferPair", "Euclidean.physical"):
        print(" -> ".join(map(name, paths[("HH", *term.split("."))])))
    print("PASS exported problem terms match, only the target proof value was excluded")
    proof_links(b, extended)



def proof_links(b, extended):
    """Check selected direct references in the actual exported proof terms."""
    edges = {
        "euclidean_transition": ["Certify.operators", "Certify.tori", "Certify.transition"],
        "Certify.tori": ["Z8.crystal", "Certify.flux"],
        "Certify.transition": ["Z8.direct"],
        "Z8.direct": ["Z8.selected", "Z8.CornerAt.pin", "Z8.Wide.coherent", "Z8.unique_boundary"],
        "Z8.CornerAt.pin": ["Z8.pinning", "Z8.Rounding.located", "Z8.Corner.singular"],
        "Z8.Wide.coherent": ["Keel.high", "Lens.three", "Drum.lower_pair", "Lens.two"],
        "Drum.lower_pair": ["Drum.inside_region", "Drum.outside"],
        "Drum.inside_region": ["Drum.along"],
        "Drum.outside": ["Drum.along"],
        "Drum.along": ["Drum.bare_bound"],
        "Z8.static_scale": ["Kubo.both_static", "Kubo.uniform"],
    }
    if extended:
        edges["Z8.direct"] += ["Z8.bounded_pair", "Z8.trace_control", "Z8.uniform_plane"]
        edges["Z8.Wide.coherent"] += ["Z8.bulk_static", "Z8.rising_plane", "Z8.rising_three"]
        edges["Z8.bounded_pair"] = ["Z8.short_sum", "Z8.short_rows"]
        edges["Z8.trace_control"] = ["Kubo.both_static", "Kubo.uniform", "Kubo.remove"]
        edges["Z8.rising_plane"] = ["Z8.static_scale"]
    else:
        edges["Z8.Wide.coherent"] += ["Z8.static_scale"]
    print("selected references in solution proof values, relative to HH")
    for src, targets in edges.items():
        n = ("HH", *src.split("."))
        assert b.project[n][0] == "thm"
        todo = [b.term(n, "value")]
        seen = set()
        refs = set()
        while todo:
            i = todo.pop()
            if i in seen:
                continue
            seen.add(i)
            _, children, ref = b.node(i)
            if ref is not None:
                refs.add(ref)
            todo.extend(children)
        for dst in targets:
            target = ("HH", *dst.split("."))
            assert target in refs and b.project[target][0] == "thm", (src, dst)
        print(src, "->", *targets)
    print("PASS references in solution proof values", sum(map(len, edges.values())))


def compare(folder, receipt):
    expected = json.loads(receipt.read_text())
    with ExitStack() as stack:
        pair = []
        for label in ("Challenge.ndjson", "Solution.ndjson"):
            file = stack.enter_context((folder / label).open("rb"))
            stream = stack.enter_context(mmap(file.fileno(), 0, access=ACCESS_READ))
            pair.append(Export(stream, label, expected["hashes"][label]))
        check_problem(*pair)


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without -O to check all assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path, help="directory with the two original NDJSON files")
    parser.add_argument("receipt", type=Path, help="JSON comparison record with export hashes")
    args = parser.parse_args()
    compare(args.folder, args.receipt)

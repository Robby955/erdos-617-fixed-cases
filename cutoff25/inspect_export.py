"""Trace the statement and proof references of the full result in a lean4export 3.1.0 file."""
from array import array
from pathlib import Path
from hashlib import sha256
import json
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled")
file = Path(sys.argv[1])
names = {0: ""}
decls = {}
literals = {}
links = [array("i") for _ in range(3)]
digest = sha256()
with file.open("rb") as f:
    for line in f:
        digest.update(line)
        record = json.loads(line)
        if "in" in record:
            item = record.get("str",record.get("num"))
            prefix = names[item["pre"]]
            names[record["in"]] = (prefix+"." if prefix else "")+str(item.get("str",item.get("i")))
        elif "ie" in record:
            i = record["ie"]
            assert i == len(links[0])
            a = b = c = -1
            if "const" in record:
                a = -2-record["const"]["name"]
            elif "app" in record:
                a,b = (record["app"][k] for k in ("fn","arg"))
            elif "forallE" in record or "lam" in record or "letE" in record:
                x = record.get("forallE",record.get("lam",record.get("letE")))
                a,b,c = x["type"],x["body"],x.get("value",-1)
            elif "proj" in record:
                a = record["proj"]["struct"]
            elif "mdata" in record:
                a = record["mdata"]["expr"]
            elif "natVal" in record:
                literals[i] = str(record["natVal"])
            else:
                assert record.keys() & {"sort","bvar","strVal"},record
            links[0].append(a)
            links[1].append(b)
            links[2].append(c)
        else:
            for kind in ("def","thm","opaque","axiom"):
                if kind in record:
                    item=record[kind]
                    decls[names[item["name"]]]=(kind,item["type"],item.get("value",-1))

def walk(start, follow):
    seen = bytearray(len(links[0]))
    pending = [start]
    used = set()
    nums = set()
    while pending:
        k = pending.pop()
        if k == -1:
            continue
        if k < 0:
            name = names[-2-k]
            if name in used:
                continue
            used.add(name)
            if follow and name in decls:
                pending.append(decls[name][2])
            continue
        if not seen[k]:
            seen[k] = 1
            if k in literals:
                nums.add(literals[k])
            pending.extend((links[0][k],links[1][k],links[2][k]))
    return used, nums

print("SHA256",digest.hexdigest())
assert digest.hexdigest() == file.with_name("export.sha256").read_text().split()[0]
required = {"Davis617."+x for x in (
    "general","Model.get_state","Model.global_rows","Model.recover","Model.witness_cap",
    "Model.penalized","Model.State.impossible","Model.State.close","Model.finish",
    "Model.State.deny","Model.State.no_large","Model.State.two_rows","one_point","two_point")}
for root in ("Davis617.missing", "Davis617.colors", "Davis617.cutoff25", "Independent617.missing"):
    kind,t,v = decls[root]
    assert kind == "thm" and v >= 0
    type_names,nums=walk(t,False)
    print(root,"statement literals",sorted(nums))
    assert "25000000" in nums
    if root != "Davis617.cutoff25":
        assert not any(n.startswith(("Erdos617.","Davis617.")) for n in type_names)
        assert {"Nat","Fin","Finset"} <= type_names
    if root in ("Davis617.missing","Davis617.colors"):
        assert {"Sym2","Sym2.IsDiag"} <= type_names
    body,_=walk(v,True)
    missing = required-body
    assert not missing,(root,missing)
    assert not any(n.startswith(("Erdos617Audit.","K617.")) or n == "sorryAx" for n in body)
    print(root,"proof chain present")
root = "Tao101a.bound"
kind, t, v = decls[root]
assert kind == "thm" and v >= 0
type_names, nums = walk(t, False)
assert "25000000" in nums and {"IsLeast", "Tao101a.thresholds"} <= type_names
body, _ = walk(v, True)
assert required <= body
assert {"Tao101a.exactEdges", "Tao101a.exactPalette", "Tao101a.exactThresholds",
        "Davis617.cutoff25"} <= body
assert "sorryAx" not in body
print(root, "threshold, equivalence and proof chain present")
print("Required proof declarations",*sorted(required),sep="\n")
print("DEPENDENCY_CHECK_OK")

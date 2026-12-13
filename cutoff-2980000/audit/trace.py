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
assert digest.hexdigest() == sys.argv[2]
required = {"Residual617.sum_after_blocking","Davis617.general","Davis617.select_cut","Davis617.getPivots","Sharp617.reciprocal","Sharp617.recip_step","Sharp617.tail"}
for case in "ABCDEFGHIJKL":
    required |= {"Case"+case+"."+x for x in (
        "Model.mark","Model.get_state","Model.global_rows","Model.recover","Model.witness_cap",
    "Model.penalized","Model.State.impossible","Model.State.close","Model.State.pair_size","Model.State.candidate_pair","Model.State.charge_total","Model.State.balance","Model.finish",
    "Model.State.remaining_sum","Model.State.block_one","Model.State.deny","Model.State.no_large","Model.State.two_rows","one_point","two_point")}
axioms = {k for k, (kind,_,_) in decls.items() if kind == 'axiom'}
print("Axiom declarations:",sorted(axioms))
assert axioms == {"propext","Classical.choice","Quot.sound"}
for name in ["Check617.uniform", "Check617.cutoff"]:
    kind,t,v = decls[name]
    assert kind == "thm" and v >= 0
    symbols, nums = walk(t,False)
    print(name,"literal values",sorted(nums))
    print(name,"constants in statement",sorted(symbols))
    assert not any(n.startswith(("Case","Erdos617.","Davis617.","Tao101a.","Check617.")) for n in symbols)
    assert {"Nat","Fin","Finset","Finset.card"} <= symbols
    assert {"2980000","1","2"} <= nums
    body,_ = walk(v,True)
    assert "sorryAx" not in body
    if name == "Check617.uniform":
        assert {"Sym2","Sym2.IsDiag","Finset.image"} <= symbols
    else:
        assert {"IsLeast","LT.lt","Prod"} <= symbols and "3" in nums
        assert {"Tao101a.exactEdges", "Tao101a.exactPalette","Tao101a.exactThresholds", "Davis617.cutoff"} <= body
    assert required <= body,required-body
    print(name,len(required),"shared proof declarations found")
    for case in "ABCDEFGHIJKL":
        print(" ",case,len([s for s in body if s.startswith("Case"+case+".")]),"reachable constants")
print("TRACE_OK")

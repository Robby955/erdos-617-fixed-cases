"""Check export identity, names and axiom set. Make an invalid copy for rejection tests."""
from pathlib import Path
import sys, json, hashlib
d=Path(sys.argv[1])
roots=(d/'roots.txt').read_text().splitlines()
seen=set()
axioms=[]
names={0:''}
h=hashlib.sha256()
bad=hashlib.sha256()
count=0
changed=0
with (d/'proof.ndjson').open('rb') as f, (d/'reject.ndjson').open('wb') as alt:
    for i,line in enumerate(f):
        h.update(line)
        if i==0:
            meta=json.loads(line)['meta']
            print(meta)
            assert meta['lean']['githash']=='6a10ac8c22beadecabdbb0919c2b50214762f91d'
        elif b'"ie":' not in line and b'"il":' not in line:
            record=json.loads(line)
            if 'in' in record:
                info=record.get('str',record.get('num'))
                prefix=names[info['pre']]
                names[record['in']]=(prefix+'.' if prefix else '')+str(info.get('str',info.get('i')))
            if 'axiom' in record:
                axioms.append(names[record['axiom']['name']])
            if 'thm' in record:
                count+=1
                t=record['thm']
                n=names[t['name']]
                if n in roots:
                    assert n not in seen and t['type']!=t['value']
                    seen.add(n)
                    print('THEOREM',n,'type',t['type'],'value',t['value'])
                    if n==roots[0]:
                        t['value']=t['type']
                        line=json.dumps(record,separators=(',',':')).encode()+b'\n'
                        changed+=1
        alt.write(line)
        bad.update(line)
print('sha256',h.hexdigest(),'theorems',count,'axioms',sorted(axioms))
assert set(axioms)=={'propext','Classical.choice','Quot.sound'}
assert seen==set(roots) and changed==1
assert h.hexdigest()==(d/'export.sha256').read_text().split()[0]
print('negative control',roots[0],bad.hexdigest())
config=json.loads((d/'nanoda.json').read_text())
config['export_file_path']=str((d/'reject.ndjson').resolve())
(d/'reject.json').write_text(json.dumps(config))
print("EXPORT_AUDIT_OK")

"""Check local rendering of the proof and its companion lemma without any web services."""
from pathlib import Path
import re
import subprocess
from html.parser import HTMLParser

class Check(HTMLParser):
    def __init__(self):
        super().__init__()
        self.links=set()
        self.ids=set()
        self.tables=[]
        self.equations=0

    def handle_starttag(self, tag, attrs):
        attr=dict(attrs)
        if tag=='a':
            self.links.add(attr['href'])
        if 'id' in attr:
            assert attr['id'] not in self.ids
            self.ids.add(attr['id'])
        if tag=='table':
            self.tables.append([])
        if tag=='tr':
            self.tables[-1].append(0)
        if tag in ('td','th'):
            self.tables[-1][-1]+=1
        if tag=='math':
            self.equations+=1
        assert tag not in ('merror','script','img','iframe')

    def handle_data(self,data):
        assert '$' not in data,data

src=root=Path(__file__).resolve().parent.parent
pieces=[]
for name in ('PROOF','PARTITION'):
    raw=(src/(name+'.md')).read_text()
    norm=re.sub(r'\$`([^`\n]+)`\$',r'$\1$',raw)
    norm=re.sub(r'(?ms)^```math\n(.*?)\n```$',lambda m:'$$\n'+m[1]+'\n$$',norm)
    norm=norm.replace('PARTITION.md','#partition')
    parts=subprocess.run(['pandoc','--fail-if-warnings','-f','markdown+tex_math_dollars','-t','html5','--mathml','--wrap=none','--id-prefix',name.lower()+'-'],input=norm,text=True,stdout=subprocess.PIPE,check=True).stdout.replace('#proof-partition','#partition')
    assert '<code' not in parts
    c=Check()
    c.feed(parts)
    assert c.equations==raw.count('```math')+raw.count('$')//2
    if name=='PROOF':
        assert c.tables==[[cols]*rows for cols,rows in [(11,13),(8,37),(8,13),(6,13),(7,13)]],c.tables
    print(name,c.equations,'expressions',sum(len(t)-1 for t in c.tables),'table rows')
    pieces.append('<article id="'+name.lower()+'">'+parts+'</article>')
template="""<!DOCTYPE html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width">
<title>A cutoff of 2.98 million for Erdős 617</title>
<style>
body{max-width:49rem;margin:0 auto;padding:clamp(1em,3vw,2.8em);color:#182939;font:18px/1.6 Georgia,serif}
h1,h2,nav{font-family:system-ui,sans-serif;line-height:1.24;letter-spacing:-.02em}h1{font-size:1.72em}h2{font-size:1.26em;margin-top:2em}
a{color:#075a70;text-underline-offset:.17em}
nav{font-size:.84em;color:#617181;display:flex;gap:1.4em;flex-wrap:wrap}
article{margin-top:2em;border-top:1px solid #ccd5db}
article>h1:first-child{margin-top:1.2em}
.math.display{overflow-x:auto;display:block;padding:.65em 0}math[display=block]{min-width:max-content}
table{display:block;overflow-x:auto;border-spacing:0;border-collapse:collapse;width:100%;margin:1.5em 0;font:14px/1.35 system-ui,sans-serif;font-variant-numeric:tabular-nums}
th,td{padding:.48em .64em;border-bottom:1px solid #dee5e9;text-align:right}th{background:#eaf2f4}th:first-child,td:first-child{text-align:left}
@media print{nav{display:none}article{break-before:page}body{font-size:11pt;padding:0}table{font-size:8pt;break-inside:avoid}th,td{padding:.35em}h2{break-after:avoid}}
</style>
<body><nav><a href="#proof">Proof</a><a href="#partition">Partition lemma</a><a href="Solution.lean">Lean statements</a><a href="README.md">Reproduction</a></nav>"""
page=template+'\n'.join(pieces)+'</body></html>\n'
check=Check()
check.feed(page)
for href in check.links:
    if href.startswith('#'):
        assert href[1:] in check.ids,href
    elif not href.startswith('https://'):
        assert (root/href).is_file(),href
print('Local links and anchors verified')
(root/'proof.html').write_text(page)

"""Build guide.html with local PDF page links, Lean sources and the executed notebook.

Supply a directory containing the original PDFs. With no argument, the script
reuses only the PDF payload from an existing guide, checking its hashes.
"""
from index import ROOT, collect
from check import audit
from pathlib import Path
import json,sys,hashlib,base64,re
b64=lambda b:base64.b64encode(b).decode()
papers,sources,declarations=collect()
audit((ROOT/'verification.txt').read_text())
dest=ROOT/'guide.html'
if len(sys.argv)==2:
    pdf=[b64((Path(sys.argv[1])/p['original']).read_bytes()) for p in papers]
else:
    seed=dest if dest.exists() else ROOT/'.guide_pdf_seed.html'
    body=seed.read_text().split('<script type="application/json" id="data">',1)[1].split('</script>',1)[0]
    pdf=json.loads(body)['pdf']
for p,bs in zip(papers,pdf,strict=True):
    assert p['sha256']==hashlib.sha256(base64.b64decode(bs)).hexdigest()
data=dict(papers=papers,src=sources,decl=declarations,pdf=pdf,book=b64((ROOT/'MatrixLab.ipynb').read_bytes()))
html=(ROOT/'tools/guide.html').read_text()
html=html.replace('@@MODS@@',str(len(sources)))
html=html.replace('@@NUM@@',str(sum(d['kind'] in ('theorem','lemma') for d in declarations)))
html=html.replace('@@NROWS@@',str(sum(len(p['claims']) for p in papers)))
html=html.replace('@@DATA@@',json.dumps(data,ensure_ascii=False,separators=(',',':')).replace('<',r'\u003c'))
dest.write_text(html)
print('Wrote',dest)

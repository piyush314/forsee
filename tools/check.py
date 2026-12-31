"""Repeat the theorem audit against a built Lake project. Use --recorded for a saved audit."""
from index import ROOT, collect, write
from collections import Counter
from pathlib import Path
import argparse, json, re, subprocess

def audit(output):
    papers,sources,declarations = collect()
    expected={x["full"] for x in declarations if x["kind"] in ("theorem","lemma")}
    seen=set()
    standard={"propext","Classical.choice","Quot.sound"}
    # Lean may wrap long dependency lists after commas.
    for line in re.sub(r'\n[ \t]+', ' ', output).splitlines():
        m=re.fullmatch(r"'(.+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)",line)
        if not m or m[1] in seen:raise ValueError(line)
        seen.add(m[1])
        if m[2] and (extra:=set(m[2].split(", "))-standard):raise ValueError((m[1],extra))
    if seen!=expected:raise ValueError(("Unexpected or missing theorems",seen^expected))
    assert len(papers)==4
    disk={f.stem for f in (ROOT/"Atlas").glob("*.lean")}
    imports=set(re.findall(r"^import Atlas\.(\w+)$",(ROOT/"Atlas.lean").read_text(),re.M))
    assert set(sources)==disk==imports, (disk-set(sources),imports^disk)
    assert sum(len(p["claims"]) for p in papers)==95
    assert sum(len(p["equations"]) for p in papers)==127
    for p in papers:
        assert [e["number"] for e in p["equations"]]==list(range(1,len(p["equations"])+1))
        assert all(1<=r["page"]<=p["pages"] for r in p["equations"]+p["claims"])
        for d in declarations:
            if d["module"] in p["modules"]:
                assert any(d["local"]==key or d["full"].endswith("."+key)
                           for row in p["claims"] for key in row["decls"]), d
    print('Audit passed for',len(seen),'theorems and',len(declarations),'mapped declarations.')
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--recorded',action='store_true')
    args=a.parse_args()
    if args.recorded:
        audit((ROOT/'verification.txt').read_text())
    else:
        write()
        subprocess.run(['lake','build'],cwd=ROOT,check=True)
        result=subprocess.run(['lake','env','lean','Audit.lean'],cwd=ROOT,
            check=True,text=True,stdout=subprocess.PIPE)
        audit(result.stdout)
        (ROOT/'verification.txt').write_text(result.stdout)

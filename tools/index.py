"""Build a Lean declaration index, check all paper links, and emit an axiom audit."""
from pathlib import Path
from collections import Counter
import json, re, csv

ROOT=Path(__file__).resolve().parents[1]
def module_index(name):
    path=ROOT/'Atlas'/(name+'.lean')
    raw=path.read_text()
    # Mask comments for declaration recognition, preserving line numbers.
    code=re.sub(r'/-.*?-/',lambda m:'\n'*m.group().count('\n'),raw,flags=re.S)
    code=re.sub(r'--[^\n]*','',code)
    if re.search(r'\b(?:sorry|admit|axiom|unsafe|implemented_by|native_decide|sorryAx)\b',code):
        raise ValueError(f'{name} contains a prohibited declaration or proof escape')
    scope=[]; dec=[]
    for i,s in enumerate(code.splitlines(),1):
        if s.startswith('namespace '): scope.append(s.split()[1])
        if s.startswith('end ') and scope and s.split()[1]==scope[-1]: scope.pop()
        m=re.match(r'^(?:@\[[^]]+\] )?(?:noncomputable )?(theorem|lemma|def|structure|inductive|abbrev|class|instance)\s+(\S+)',s)
        if m:
            kind,local=m.groups()
            dec.append(dict(full='.'.join(scope+[local]),local=local,module=name,line=i,kind=kind))
    return raw,dec

def collect():
    papers=json.loads((ROOT/'coverage.json').read_text())
    src={};decl=[]
    for p in papers:
        ds=[]
        for mod in p['modules']:
            src[mod],items=module_index(mod)
            ds+=items
        cross=[]
        for mod,keys in p.get("related",{}).items():
            items=module_index(mod)[1]
            cross.extend(d for d in items if d["local"] in keys)
            assert set(keys)<={d["local"] for d in items}
        missing=[]
        for row in p['claims']:
            for key in row['decls']:
                matches=[d for d in ds+cross if d['local']==key or d['full'].endswith('.'+key)]
                if len(matches)!=1: missing.append((key,[m['full'] for m in matches]))
        if missing: raise ValueError((p['key'],missing))
        decl+=ds
    assert len({d['full'] for d in decl})==len(decl)
    return papers,src,decl

def write():
    papers,src,decl=collect()
    thms=[d['full'] for d in decl if d['kind'] in ('theorem','lemma')]
    (ROOT/'Audit.lean').write_text('import Atlas\n\n'+'\n'.join('#print axioms '+t for t in thms)+'\n')
    with (ROOT/'declarations.csv').open('w',encoding='utf8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(decl[0])); w.writeheader(); w.writerows(decl)
    with (ROOT/'claims.csv').open('w',encoding='utf8',newline='') as f:
        w=csv.writer(f);w.writerow(['paper','id','page','title','status','scope','lean'])
        for p in papers:
            for r in p['claims']:
                w.writerow([p['key'],*[r[x] for x in ('id','page','title','status','scope')],' '.join(r['decls'])])
    print(len(thms),'theorems,',len(decl),'declarations')
    print(Counter(r['status'] for p in papers for r in p['claims']))
    print('Unlinked helpers by module')
    for p in papers:
        links={k for r in p['claims'] for k in r['decls']}
        print(p['key'],[d['local'] for d in decl if d['module'] in p['modules'] and not any(d['local']==k or d['full'].endswith('.'+k) for k in links)])
if __name__=='__main__':write()

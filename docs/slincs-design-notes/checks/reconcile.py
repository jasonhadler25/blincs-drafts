"""Read-only medians, checksums and provenance. Works on pinned git objects, not dashboard strings.
Use: python3 -B reconcile.py /path/to/bench-sigs. Standard library only.
"""
from collections import Counter,defaultdict
import hashlib, json, statistics, subprocess as sp,sys, pathlib
b=pathlib.Path(sys.argv[1]) if len(sys.argv)>1 else pathlib.Path(__file__).resolve().parent.parent/'commit-bench-sigs'
def git(*a):return sp.check_output(['git','-C',b,*a],timeout=8)
def ref(commit):return git('rev-parse',commit).decode().strip()
rows={}
refs={'paper':('260838c4','2026-12-10-blincs-128'),'wave2':('764c00d','2026-12-11-blincs-128-wave2'),'first-0180':('ec421cee','2026-12-11-blincs-128-0180'),'before':('6264835^','2026-12-11-blincs-128-0180'),'merge':('6264835','2026-12-11-blincs-128-0180'),'main':('393cc41f','2026-12-11-blincs-128-0180')}
for label,(pin,name) in refs.items():
    rev=ref(pin)
    def get(p):return git('show',f'{rev}:{p}')
    def result(p):return get(f'results/{name}/{p}')
    metrics=json.loads(get('docs/metrics.json')) if name.endswith('0180') else None
    print('\n',label,name,rev,'\n keygen64 / sign64 / verify64 / sign1MiB / verify1MiB in µs per call; 64B observations Sign/Verify')
    if metrics:print(' metrics metadata',metrics['provenance']['blincs_128']['source_commit'],metrics['provenance']['blincs_128']['source_version'])
    rows[label]={}; meta=set(); mismatches=[]; num=0
    for s in result('SHA256SUMS').decode().splitlines():
        sha,path=s.split()
        if not path.endswith('.tsv'):continue
        data=result(path); ok=hashlib.sha256(data).hexdigest()==sha
        if not ok:mismatches.append(path)
        host=path.split('/')[-1].split('.')[0];samples=defaultdict(list);r=[];current=None
        for ln in data.decode().splitlines():
            f=ln.split('\t')
            if f[0]=='#meta' and len(f)==3:
                if f[1]=='contender':current=f[2]
                elif current=='blincs_128' and f[1] in ('source_version','source_commit'):meta.add(f[2])
            if f[0]!='blincs_128':continue
            r.append(ln);w,point=f[1:3]; samples[w,point].append(int(f[5])/int(f[4])/1000.)
        rows[label][host]=r
        med={k:round(statistics.median(x),3) for k,x in samples.items()}
        if metrics:
            hh=metrics['hosts'][host]['contenders']['blincs_128']
            for (w,pt),v in med.items():
                assert v==hh[w][pt],(label,host,w,pt,v,hh[w][pt]);num+=1
        print(f' {host:15}',*(med[k] for k in [('keygen','seed'),('sign','64 B'),('verify','64 B'),('sign','1 MiB'),('verify','1 MiB')]),[len(samples[w,'64 B']) for w in ['sign','verify']])
    print('raw metadata',sorted(meta),'checksums mismatched',mismatches,'median cells matched',num)
    assert len(rows[label])==7 and not mismatches
    if metrics: assert num==91
for a,x in [('wave2','main'),('first-0180','before'),('before','merge'),('merge','main'),('first-0180','main')]:
    same=sum(rows[a][k]==z for k,z in rows[x].items())
    print(a,'vs',x,'BLINCS-only data rows:',sum(map(len,rows[a].values())),sum(map(len,rows[x].values())), 'hosts matching as ordered lines',same,'hosts matching as line multisets',sum(Counter(rows[a][k])==Counter(z) for k,z in rows[x].items()))
    assert same==(0 if a=='wave2' else 7)

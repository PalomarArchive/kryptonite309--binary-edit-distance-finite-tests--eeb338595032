"""Replay both orientations, fail on disagreement, and retain progress per pair."""
from pathlib import Path
import os,sys,time,datetime,subprocess,json,hashlib,tempfile,concurrent.futures
from fractions import Fraction as Q
from design import build
here=Path(__file__).resolve().parent
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(f):return json.loads(f.read_bytes())
def save(f,obj):
    t=f.with_suffix('.tmp')
    t.write_text(json.dumps(obj,indent=2)+'\n');t.replace(f)
def check(ok,msg):
    if not ok:raise RuntimeError(msg)
def run(scratch,threads):
    lock=read(here/'sample-lock.json')
    plan=read(here/'plan.json')
    raw=here/'sample.bin'
    check(sha(raw)==lock['sample_sha256'] and sha(here/'plan.json')==lock['plan_sha256'],'changed plan')
    check(all(sha(here/f)==h for f,h in plan['code_hashes'].items()),'source')
    check(all(v==plan[k] for k,v in build().items()),'plan')
    src=here/'distance.cpp'
    exe=scratch/'compute'
    recfile=here/'measurements.json'
    flags=['g++','-std=c++20','-O3','-fwrapv','-march=native','-Wall','-Wextra','-Wno-maybe-uninitialized','-Wno-uninitialized','-Werror']
    subprocess.run([*flags,src,'-o',exe],check=True)
    tests=subprocess.check_output([exe,'test'],text=True).strip()
    mode='wave' if tests.endswith('waves 203') else 'strip'
    print(tests,mode,flush=True)
    edition=dict(sample=sha(raw),source=sha(src),compiler=subprocess.check_output(['g++','--version'],text=True).splitlines()[0],
                 flags=flags,plan=sha(here/'plan.json'),test=tests)
    rec=read(recfile) if recfile.exists() else dict(edition=edition,started=now(),results={})
    check(rec['edition']==edition,'Use a fresh copy to replay an edited edition or a different compiler')
    rec.update(status='running',workers=threads);save(recfile,rec)
    def job(m,i):
        output=subprocess.check_output([exe,m,raw,str(i)],text=True).strip()
        mn,ix,d,t=output.split()
        check(mn==m and int(ix)==i and 0<=int(d)<=plan['length'],'output')
        return dict(mode=m,index=i,distance=int(d),seconds=float(t),completed=now())
    with concurrent.futures.ThreadPoolExecutor(max_workers=threads) as pool:
        tasks={pool.submit(job,m,i):m+str(i) for i in range(plan['samples'])
               for m in [mode,'flat'] if m+str(i) not in rec['results']}
        for f in concurrent.futures.as_completed(tasks):
            k=tasks[f]
            rec['results'][k]=f.result();rec.update(updated=now())
            save(recfile,rec);print(rec['updated'],k,len(rec['results']),'of 16',flush=True)
    ds=[[rec['results'][m+str(i)]['distance'] for i in range(plan['samples'])] for m in [mode,'flat']]
    check(ds[0]==ds[1],'orientations disagree')
    estimate=Q(sum(ds[0]),plan['total_length'])
    lo=estimate-Q(plan['error'])-Q(plan['bias']);hi=estimate+Q(plan['error'])
    check(hi-lo==Q(plan['interval_width']),'width')
    rec.update(status='passed',finished=now(),aggregate=sum(ds[0]),distances=ds[0],average=str(estimate),
         conditional_interval=[str(lo),str(hi)],population_assumption=plan['law'],
         caution='The result is a sample-based interval. The stored bits and the computational outputs have no intrinsic confidence level.')
    save(recfile,rec)
    print(rec['distances'],[float(v) for v in [lo,estimate,hi]],flush=True)
if __name__=='__main__':
    n=int(sys.argv[1]) if len(sys.argv)>1 else 4
    check(0<n<=16,'workers')
    with tempfile.TemporaryDirectory(prefix='edit91-stat-') as d:run(Path(d),n)

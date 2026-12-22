"""Replay only metadata, the endpoints and design. No sampling or distance computation."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,json
from design import build
here=Path(__file__).resolve().parent
def read(p):return json.loads((here/p).read_bytes())
def need(x,k):
    if not x:raise RuntimeError(k)
def sha(f):return hashlib.sha256((here/f).read_bytes()).hexdigest()
def validate():
    design=read('plan.json');rec=read('measurements.json');lock=read('sample-lock.json');tests=read('controls.json')
    need(rec['status']=='passed','replay both orientations')
    need(all(v==design[k] for k,v in build().items()),'changes to experiment design')
    need(sha('plan.json')==lock['plan_sha256']==rec['edition']['plan'],'plan')
    need(sha('sample.bin')==lock['sample_sha256']==rec['edition']['sample'],'input')
    need((here/'sample.bin').stat().st_size==lock['bytes']==8388608,'input size')
    need(sha('distance.cpp')==rec['edition']['source'],'algorithm')
    need(all(sha(k)==v for k,v in design['code_hashes'].items()),'pre-draw scripts')
    need(all(sha(k)==v for k,v in tests['files'].items()),'control files')
    need('PASS tests 280' in tests['sanitized']['stdout'] and
        '65536 ordered input pairs passed' in tests['exhaustive']['stdout'] and
        '48 sample windows passed' in tests['exhaustive']['stdout'],'controls')
    need(design['local_design_utc']<=lock['local_sample_utc']<rec['started']<rec['finished'],'order')
    items=rec['results'];need(len(items)==16,'sample count')
    a='wave' if 'wave0' in items else 'strip'
    sums=[]
    for i in range(8):
        left,right=(items[p+str(i)] for p in (a,'flat'))
        need(left['mode']==a and right['mode']=='flat' and left['index']==right['index']==i and
             0<=left['distance']==right['distance']<=2**22,'orientation mismatch')
        sums.append(left['distance'])
    need(rec['distances']==sums and rec['aggregate']==sum(sums),'aggregate')
    n=8*2**22
    avg=Q(sum(sums),n)
    lo=Q(sum(sums)-24576,n)-Q(1,370)
    hi=Q(sum(sums)+24576,n)
    need(hi-lo==Q(1579,378880),'design')
    need(rec['average']==str(avg) and rec['conditional_interval']==[str(lo),str(hi)],'interval')
    print('Both paths agree on all',len(sums),'distances. No distances rerun by this check.')
    print('Sum',sum(sums),'mean per letter',avg)
    print('Interval under stated model',lo,hi,'width',hi-lo)
    return dict(sum=sum(sums),mean=str(avg),lower=str(lo),upper=str(hi),width=str(hi-lo))
if __name__=='__main__':validate()

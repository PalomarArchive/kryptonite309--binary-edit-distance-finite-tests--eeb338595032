"""Single local draw. No selection on outcomes. The analysis only reads the recorded corpus."""
from pathlib import Path
import datetime,hashlib,json,secrets
from design import build
here=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')
def write(f,r):
    with f.open('x',encoding='utf-8',newline='\n') as h:
        json.dump(r,h,indent=2);h.write('\n')
def main():
    plan=build()
    contract=here/'plan.json'
    lock=here/'sample-lock.json'
    raw=here/'sample.bin'
    if any(p.exists() for p in (contract,lock,raw)):raise FileExistsError('Do not redraw a completed or partial plan')
    plan.update(local_design_utc=now(),law='target law is independent uniform bits, conditional sampling interpretation',
      generator='one call to secrets.token_bytes on the local host, file retained',
      layout='8 pairs in index order. In each pair the two words are adjacent, bits least significant first per byte.',
      analysis='Aggregate all eight integer distances, divide by 33554432. Subtract 3/4096 and 1/370 for the lower endpoint. Add 3/4096 for the upper endpoint.',
      validation='Run two bit-parallel computations with different orientations, compare exact distances. Report no estimate on disagreement until resolved. No subsampling or replacement.',
      code_hashes={n:sha((here/n).read_bytes()) for n in ('design.py','draw.py')},
      limits='Internal, no external timestamp. No reliance on width-four, seven or eight numerical instances. No assertion that stored bits are provably random.')
    write(contract,plan)
    data=secrets.token_bytes(plan['total_length']//4)
    with raw.open('xb') as h:h.write(data)
    record=dict(local_sample_utc=now(),plan_sha256=sha(contract.read_bytes()),sample_sha256=sha(data),bytes=len(data))
    write(lock,record);print(record)
if __name__=='__main__':main()

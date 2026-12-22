"""Differential checks for the exact distance routines, including sanitizers."""
import json,subprocess,tempfile,hashlib
from pathlib import Path
here=Path(__file__).resolve().parent
def main():
    with tempfile.TemporaryDirectory(prefix='test-binary-91-') as d:
        d=Path(d)
        driver=d/'runner.cpp'
        text=(here/'distance.cpp').read_text()
        if text.count('int main(int argc,char** argv)')!=1:raise RuntimeError('entry')
        driver.write_text(text.split('int main(int argc,char** argv)')[0]+(here/'control.cpp').read_text())
        reports={}
        for label,source,extra,args in [('sanitized',here/'distance.cpp',
            ['-O1','-fsanitize=address,undefined','-fno-sanitize-recover=all','-no-pie'],['test']),
            ('exhaustive',driver,['-O3'],[])]:
            flags=['g++','-std=c++20','-fwrapv','-march=native',*extra]
            subprocess.run([*flags,str(source),'-o',str(d/label)],check=True)
            data=subprocess.check_output([str(d/label),*args],cwd=here,text=True).strip()
            print(label,data)
            reports[label]={'settings':flags,'stdout':data}
        reports['files']={n:hashlib.sha256((here/n).read_bytes()).hexdigest()
            for n in ['control.cpp','distance.cpp','sample.bin','controls.py']}
        (here/'controls.json').write_text(json.dumps(reports,indent=2)+'\n')
if __name__=='__main__':main()

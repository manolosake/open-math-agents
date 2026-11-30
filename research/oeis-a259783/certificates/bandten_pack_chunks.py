from pathlib import Path
import re
base=Path(__file__).resolve().parent
s=(base/'BandwidthFiveData.lean').read_text()
head=s[:s.index('def s : ℕ')]
body=["import Std","","namespace BandwidthFiveData","def stitch (a b k : Nat) : Nat := a + (b <<< k)",""]
sources={"s":"bandten-small-5.txt",**{a.lower():"bandten-five-"+a+".txt" for a in "PQUV"}}
def tohex(path):
    seq=list(map(int,path.read_text().split()))
    raw=bytearray()
    for k in range(0,len(seq),8):
        raw+=sum(v<<(3*i) for i,v in enumerate(seq[k:k+8])).to_bytes(3,'little')
    return format(int.from_bytes(raw,'little'),'x')
for label,name in sources.items():
    h=tohex(base/name)
    pieces=[]
    for i in range(0,len(h),1024):
        a=h[max(0,len(h)-i-1024):len(h)-i]
        var=label+'c'+str(i//1024)
        body.append('def '+var+' : Nat := 0x'+a+'\n')
        pieces.append((var,len(a)*4))
    level=0
    while len(pieces)>1:
        later=[]
        for i in range(0,len(pieces),2):
            if i+1==len(pieces):
                later.append(pieces[i]); continue
            low,bits=pieces[i]; high,more=pieces[i+1]
            var=label+'g'+str(level)+'c'+str(i//2)
            body.append(f'def {var} : Nat := stitch {low} {high} {bits}')
            later.append((var,bits+more))
        pieces=later
        level+=1
    body.append(f'def {label} : Nat := {pieces[0][0]}\n')
body+=['end BandwidthFiveData']
out=base/'BandwidthFiveRead.lean'
out.write_text('\n'.join(body)+'\n')
print(out.stat().st_size)

"""Permute bit positions cyclically to remove the expensive shuffle of all frontier entries."""
import argparse
import time
from pathlib import Path

def compute(w, terms):
    bits=2*w; entries=1<<bits; lanes=8
    full=(1<<(entries*lanes))-1; ones=full//255
    is_one=[int.from_bytes((bytes(1<<j)+bytes([255])*(1<<j))*(1<<(bits-1-j)), 'little')
            for j in range(bits)]
    allowed=int.from_bytes(bytes(255 if bin(k).count('1')==w else 0 for k in range(entries)), 'little')
    high=128*ones; nibble=15*ones
    def subtract(x, k):
        return x-k*(((x+(128-k)*ones)&high)>>7)
    boundary=(1<<w)-1; x=1<<(lanes*boundary)
    values=[]
    for n in range(terms):
        j=n%bits
        values.append((x>>(lanes*boundary))%256)
        z=(x&is_one[j])>>(lanes*(1<<j))
        y=x+sum(z<<(lanes*(1<<k)) for k in range(bits) if k not in (j,(j+w)%bits))
        y &= allowed
        b=(y&nibble)+((y>>4)&nibble)
        x=subtract(subtract(b,10),5)
        boundary=((boundary<<1)|(boundary>>(bits-1)))%(1<<bits)
    return values

if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('terms',type=int)
    args.add_argument('--width',type=int,default=10)
    a=args.parse_args(); start=time.monotonic()
    v=compute(a.width,a.terms)
    if a.width==10:
        ref=list(map(int,Path('bandten-small-5.txt').read_text().split()))[:a.terms]
        assert v==ref, [(k,x,y) for k,(x,y) in enumerate(zip(v,ref)) if x!=y][:10]
    print('width',a.width,'terms',len(v),'seconds',round(time.monotonic()-start,3),'last',v[-4:])

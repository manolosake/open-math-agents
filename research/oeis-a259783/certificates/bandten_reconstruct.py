"""Recover the Padé fraction in F_p[X] using polynomial division and half-GCD; check the Bézout identity."""
import sys
from pathlib import Path

base=Path(__file__).resolve().parent
sys.path.insert(0,str(base/'flint-dep'))
from flint import nmod_poly
p=65521
def poly(c):return nmod_poly(c,p)
zero,one=poly([]),poly([1]); identity=(one,zero,zero,one)
def high(f,k):return poly(f.coeffs()[k:]) if k>0 else f
def action(M,a,b):return M[0]*a+M[1]*b,M[2]*a+M[3]*b
def matmul(A,B):return (A[0]*B[0]+A[1]*B[2], A[0]*B[1]+A[1]*B[3],A[2]*B[0]+A[3]*B[2],A[2]*B[1]+A[3]*B[3])
def step(A,q):return (A[2],A[3],A[0]-q*A[2],A[1]-q*A[3])
def half(a,b):
    m=(a.degree()+1)//2
    if b.degree()<m:return identity
    if a.degree()<=80:
        A=identity
        while b.degree()>=m:
            q,r=divmod(a,b);a,b=b,r;A=step(A,q)
        return A
    A=half(high(a,m),high(b,m));c,e=action(A,a,b)
    if e.degree()<m:return A
    q,f=divmod(c,e);A=step(A,q)
    if f.degree()<m:return A
    h=2*m-e.degree()
    return matmul(half(high(e,h),high(f,h)),A)
def reconstruct(s,d):
    F=poly(s[:2*d]); X=poly([0,1])**(2*d); M=half(X,F)
    C,P=action(M,X,F);Q=M[3]
    assert C.degree()>=d>P.degree() and Q.degree()<=d and Q[0]!=0
    c=pow(int(Q[0]),-1,p);return c*P,c*Q

def dump(name,f):
    (base/f'bandten-{name}.txt').write_text(''.join(str(int(c))+'\n' for c in f.coeffs()))
if __name__=='__main__':
    s=list(map(int,(base/'bandten-residues.txt').read_text().split()));d=92890
    P,Q=reconstruct(s,d)
    G,U,V=P.xgcd(Q);assert G==one and U*P+V*Q==one and Q.degree()==d
    assert all(int(v)==0 for v in (Q*poly(s)-P).coeffs()[:len(s)])
    for name,f in [('P',P),('Q',Q),('U',U),('V',V)]: dump(name,f)
    print('Independent half-GCD reconstruction confirmed degrees',P.degree(),Q.degree())

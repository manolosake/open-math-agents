"""Constantes ópticas. Intervalos racionales para la desigualdad y contraste de cuadratura."""
from fractions import Fraction as Q
from math import erfc, exp, log2, pi, sqrt, factorial, isqrt

class I:
    def __init__(self, a, b=None):
        self.lo=Q(a); self.hi=Q(a if b is None else b)
        assert self.lo<=self.hi
    def __add__(self,o):
        o=iv(o); return I(self.lo+o.lo,self.hi+o.hi)
    __radd__=__add__
    def __neg__(self): return I(-self.hi,-self.lo)
    def __sub__(self,o): return self+(-iv(o))
    def __rsub__(self,o): return iv(o)-self
    def __mul__(self,o):
        o=iv(o); vals=[a*b for a in (self.lo,self.hi) for b in (o.lo,o.hi)]
        return I(min(vals),max(vals))
    __rmul__=__mul__
    def reciprocal(self):
        assert self.lo>0
        return I(1/self.hi,1/self.lo)
    def __truediv__(self,o): return self*iv(o).reciprocal()
    def __rtruediv__(self,o): return iv(o)/self

def iv(o): return o if isinstance(o,I) else I(o)

def rounded(o,precision=10**24):
    o=iv(o)
    return I(Q(o.lo*precision//1,precision),Q(-((-o.hi)*precision//1),precision))

def sqroot(q):
    prec=10**26
    n=isqrt(q.numerator*prec**2//q.denominator)
    return I(Q(n,prec),Q(n+1,prec))

def atan_inv(k):
    q=Q(1,k)
    s=sum((-1)**i*q**(2*i+1)/(2*i+1) for i in range(32))
    return I(s,s+q**65/65)

PI=rounded(16*atan_inv(5)-4*atan_inv(239))
inv_sqrt_2pi=rounded(1/I(sqroot(2*PI.lo).lo,sqroot(2*PI.hi).hi))
def exponential(q):
    N=90
    s=sum(q**j/factorial(j) for j in range(N))
    return rounded(I(s,s+q**N/factorial(N)/(1-q/(N+1))))

def tail(y):
    # Taylor integrado de exp(-u^2/2); se encierra el resto con el siguiente término.
    def point(v):
        N=100
        terms=[(-1)**j*v**(2*j+1)/(2**j*factorial(j)*(2*j+1)) for j in range(N+1)]
        return rounded(Q(1,2)-inv_sqrt_2pi*I(sum(terms[:N]),sum(terms)))
    y=rounded(iv(y))
    return I(point(y.hi).lo,point(y.lo).hi)

def natlog(o):
    def point(q):
        # Reducción por potencias de dos, serie de atanh con cota geométrica.
        k=0
        while q<1: q*=2; k-=1
        while q>=2: q/=2; k+=1
        def series(a):
            h=(a-1)/(a+1)
            N=35
            s=2*sum(h**(2*i+1)/(2*i+1) for i in range(N))
            return rounded(I(s,s+2*h**(2*N+1)/((2*N+1)*(1-h*h))))
        return rounded(series(q)+k*series(Q(2)))
    o=rounded(o)
    return I(point(o.lo).lo,point(o.hi).hi)

z=Q(3,2);E=exponential(z*z/2);kappa=z*z/(1+E)
s=tail(z)-tail(3*z/2)+tail(5*z/2)-tail(7*z/2)
P=2*(1+E)*(s+I(0,tail(9*z/2).hi))
K=rounded(P*kappa*kappa)
# Para el factor SEP se utiliza la expresión analítica del instrumento de conteo.
E3=exponential(Q(3));Pstar=tail(sqroot(Q(2)))*(Q(7,2)+E3)/24
F=rounded((1+(E3-1)/(Q(7,2)+E3))/2)
H=rounded(1+(F*natlog(F)+(1-F)*natlog((1-F)/3))/natlog(2))
B=rounded(Pstar*H/9)
coef=rounded(K*B)
assert K.lo>Q(13566,100000) and coef.lo>Q(459,10**6)
print("P y pendiente",float(P.lo),float(kappa.lo))
print("Intervalo de transferencia",float(K.lo),float(K.hi))
print("Intervalo SEP",float(coef.lo),float(coef.hi))

def check_integral(t,sep):
    normal=lambda s:exp(-s*s/(2*t))/sqrt(2*pi*t)
    Qn=lambda y:erfc(y/sqrt(2))/2
    v=sep/sqrt(t)
    expected=2*(1+exp(v*v/2))*(Qn(v)-Qn(1.5*v)+sum(Qn((2*j+.5)*v)-Qn((2*j+1.5)*v) for j in range(1,28)))
    l=exp(-sep**2/(2*t)); c=exp(-t*sep**2/2)
    integ=trace=coherence=0.
    for j in range(-19,20):
        N=1200; dx=sep/N
        for k in range(N):
            s=(2*j-.5)*sep+(k+.5)*dx
            w=normal(s); plus=normal(s+sep); minus=normal(s-sep)
            h=exp(-abs(s)*sep/t)
            a0,a1=(1,h) if s>=0 else (h,1)
            b0,b1=a1,a0
            m0=a0*b0*w
            m1=a0*b1*plus
            m2=a1*b0*minus
            m3=a1*b1*w
            assert abs(m1-m2)<1e-14 and abs(m1-m0*l)<1e-14
            trace+=(2*w+plus+minus)*dx/2
            integ+=(m0+m1+m2+m3)*dx/2
            coherence+=(m0*(1+c))*dx/2
    assert abs(trace-1)<2e-12 and abs(integ-expected)<3e-7
    assert abs(2*coherence/integ-1-(c-l)/(1+l))<2e-11
for t in (.8,.97,1.):
    for sep in (.7,1.5,2.):
        check_integral(t,sep)
print("Nueve integraciones de la densidad y de los dos filtros correctas.")

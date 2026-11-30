"""Compara los filtros con operaciones sobre matrices complejas en el espacio físico."""
import math
import numpy as np


def bell(d):
    return np.eye(d).reshape(-1)/math.sqrt(d)


def calcular(d,k,y,A,B):
    f = y/d
    b = (1-f)/(d*d-1)
    phi = bell(d)
    rho = b*np.eye(d*d) + (f-b)*np.outer(phi,phi)
    L = np.kron(A.conj(),B)
    sigma = L@rho@L.conj().T
    p = float(sigma.trace().real)
    z = k*float((bell(k)@sigma@bell(k)).real)/p
    return p,z


def matrices():
    rng = np.random.default_rng(209133)
    casos = 0
    for d,k in [(2,2),(2,5),(3,2),(4,3),(6,2),(7,4),(8,3)]:
        for y in [1,1.015,(1+d)/2,d]:
            ell = min(k,d)
            beta = (d-ell)/(d*ell-1)
            opt = (y+beta)/(1+beta*y)
            b = (1-y/d)/(d*d-1)
            alfa = y/d-b
            for i in range(14):
                def toma():
                    C = rng.normal(size=(k,d))+1j*rng.normal(size=(k,d))
                    return C/np.linalg.norm(C,ord=2)
                A=toma(); B=A if i%3==0 else toma()
                if i==13:
                    A=np.eye(k,d,dtype=complex); B=A.copy()
                p,z=calcular(d,k,y,A,B)
                T=np.vdot(A,A).real*np.vdot(B,B).real
                M=A@B.conj().T
                S=np.vdot(M,M).real
                U=abs(np.trace(M))**2
                V=np.trace((A@A.conj().T)@(B@B.conj().T)).real
                assert abs(p-(b*T+alfa*S/d))<8e-13
                assert abs(p*z-(b*V+alfa*U/d))<8e-13
                assert z<=opt+8e-13 and p*max(z-1,0)/(k-1)<=(y-1)/(d-1)*S/d+8e-13
                if i==13:assert abs(z-opt)<8e-13
                casos+=1
    print(casos,"operaciones contrastadas contra el estado completo")


def ejemplos():
    for x in (.04,.02,.01,.005):
        d=2**math.ceil(math.log2(math.log(1/x)/x));n=math.ceil(3/x)
        y=1.;logp=0.
        for _ in range(n):
            a=(1+x)*y
            logp+=math.log((2*d*a-1+d*(2*d-a))/(4*d*d-1))
            beta=d/(2*d*d-1);y=(a+beta)/(1+beta*a)
        p=(d*y-1+2*(d-y))/(d*d-1)
        beta=(d-2)/(2*d-1)
        print("x",x,"D",d,"n",n,"F",round((y+beta)/(1+beta*y)/2,6),
              "-x ln(p)",round(-x*(logp+math.log(p)),6))
    print("Límite con n x = 3:",(math.exp(3)+.5)/(math.exp(3)+2),3*math.log(2))



def controles():
    rng=np.random.default_rng(383918)
    I=np.eye(2); X=np.array([[0,1],[1,0]]); Z=np.diag([1,-1]); Y=1j*X@Z
    paulis=[I,X,Z,Y]
    cuenta=0
    for d in (2,4):
        ps=paulis if d==2 else [np.kron(u,v) for u in paulis for v in paulis]
        vecs=np.column_stack([(np.kron(np.eye(d),p)@bell(d)) for p in ps])
        for prueba in range(5):
            g=1+prueba%(d*d-1); P=ps[g]
            chi=np.array([1 if np.allclose(p@P,P@p) else -1 for p in ps])
            perm=np.array([int(np.argmax([abs(np.trace(z.conj().T@P@p)) for z in ps])) for p in ps])
            dy=1+(d-1)*.4
            prob=rng.dirichlet(np.ones(d*d)) if prueba%2 else np.full(d*d,(1-dy/d)/(d*d-1))
            if prueba%2==0:prob[0]=dy/d
            rho=(vecs*prob)@vecs.conj().T
            for x in (.01,.2):
                zeta=(1+2*x)/3
                raw=zeta*np.outer(bell(2),bell(2))+(1-zeta)*np.eye(4)/4
                estado=np.kron(rho,raw).reshape(d,d,2,2,d,d,2,2).transpose(0,2,1,3,4,6,5,7).reshape(4*d*d,4*d*d)
                for w in (0,.13,.63,1):
                    U=math.sqrt(1-w)*np.eye(d)+1j*math.sqrt(w)*P
                    def lado(V,signo):
                        return np.stack((np.eye(d),signo*V),axis=2).reshape(d,2*d)/math.sqrt(2)
                    for signo in (1,-1):
                        L=np.kron(lado(U.conj(),1),lado(U,signo))
                        salida=2*L@estado@L.conj().T
                        exacta=np.diag(vecs.conj().T@salida@vecs).real
                        ph=(1+signo*zeta*(1-w+w*chi))/2
                        flip=(1-zeta)*w/4+(1+zeta)*w*(1-w)*(chi==-1)/2
                        pred=(ph-flip)*prob+flip[perm]*prob[perm]
                        assert np.max(abs(pred-exacta))<2e-13
                        baseflip=(1-zeta)*w/4
                        mez=(ph-baseflip)*prob+baseflip*prob[perm]
                        if signo==1:t=w
                        else:t=(1+zeta)*w*(1-w)/((1-zeta)*(1-w)+2*zeta*w)
                        recon=np.where(chi==-1,(1-t)*mez+t*mez[perm],mez)
                        assert np.max(abs(recon-exacta))<2e-13
                        if prueba%2==0:
                            beta=(1-dy/d)/(d*d-1);alpha=dy/d-beta
                            if signo==1 or d>=4:
                                assert abs(max(exacta)-exacta[0])<2e-13
                            assert abs(2*d*exacta[0]-(dy*(1+signo*zeta)-d*alpha*(1-zeta)*w/2))<2e-13
                            assert abs(2*sum(exacta)-(1+signo*zeta*(1-d*d*beta*w)))<2e-13
                        cuenta+=1
    print(cuenta,"signos de controles débiles contrastados con Kraus complejos")



def coherencia():
    rng=np.random.default_rng(6461)
    X=np.array([[0,1],[1,0]],complex);Z=np.diag([1.,-1.])
    casos=0
    for d,P in [(2,1j*X@Z),(4,np.kron(1j*X@Z,X))]:
        pa=np.kron(P.conj(),P)
        for zeta in (.34,.55,.87):
            raw=zeta*np.outer(bell(2),bell(2))+(1-zeta)*np.eye(4)/4
            C=rng.normal(size=(d*d,d*d))+1j*rng.normal(size=(d*d,d*d))
            rho=C@C.conj().T;rho/=rho.trace()
            off=(rho-pa@rho@pa)/2
            for corr in (True,False):
                rho0=rho-off if corr else rho
                off0=(rho0-pa@rho0@pa)/2
                state=np.kron(rho0,raw).reshape(d,d,2,2,d,d,2,2).transpose(0,2,1,3,4,6,5,7).reshape(4*d*d,4*d*d)
                for h in (-1,1):
                    def instrumento(t):
                        U=math.cos(t)*np.eye(d)+1j*math.sin(t)*P
                        medio=math.cos(t/2)*np.eye(d)-1j*math.sin(t/2)*P
                        def lado(V,sg):
                            return np.stack((np.eye(d),sg*V),axis=2).reshape(d,2*d)/math.sqrt(2)
                        L=np.kron(medio.conj()@lado(U.conj(),1),medio@lado(U,h))
                        return 2*L@state@L.conj().T
                    cero,uno=instrumento(0),instrumento(math.pi/2)
                    for t in (.12,.48,.91,1.33):
                        c=math.cos(t);z=instrumento(t)
                        mezcla=c*c*cero+(1-c*c)*uno
                        assert np.linalg.norm(z-mezcla-(1+h*zeta)*c*(1-c)*off0/2)<1.5e-13
                        casos+=1
    print(casos,"identidades de coherencia, incluidos estados arbitrarios")


if __name__=="__main__":
    matrices()
    controles()
    coherencia()
    ejemplos()

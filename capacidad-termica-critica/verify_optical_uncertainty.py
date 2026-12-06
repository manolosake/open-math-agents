"""Independent finite matrix and Gaussian quadrature checks for the research note."""
from fractions import Fraction as Rat
from itertools import product
from math import asin, ceil, exp, log, pi, sqrt
import numpy as np


def normal_nodes(dim=1, order=56):
    nodes, w = np.polynomial.hermite.hermgauss(order)
    grid = np.array(list(product(range(order), repeat=dim)))
    return sqrt(2)*nodes[grid], np.prod(w[grid]/sqrt(pi), axis=1)


def pointer_statistics(points, priors, a, order=56):
    points, priors = np.asarray(points), np.asarray(priors)
    nodes, weights = normal_nodes(points.shape[1], order)
    mmse = info = 0.
    for vector, prior in zip(points, priors):
        if prior <= 0:
            continue
        y = vector + nodes/(2*sqrt(a))
        sq = np.sum((y[:,None,:]-points[None,:,:])**2, axis=2)
        logs = np.log(priors) - 2*a*sq
        maxima = logs.max(axis=1, keepdims=True)
        norm = maxima[:,0]+np.log(np.exp(logs-maxima).sum(axis=1))
        post = np.exp(logs-norm[:,None])
        mean = post @ points
        mmse += prior*weights @ np.sum((vector-mean)**2,axis=1)
        info += prior*weights @ (-np.sum(nodes**2,axis=1)/2-norm)
    return mmse,info


def psd_root(matrix):
    eig, vec = np.linalg.eigh((matrix+matrix.conj().T)/2)
    assert eig.min() > -1e-11
    return (vec*np.sqrt(np.maximum(eig,0)))@vec.conj().T


def parallel_checks():
    grids = [
        ([[-.75],[.75]],[.5,.5]), ([[-1.1],[.2],[1.7]],[.2,.35,.45]),
        ([[0.,0.],[.8,-.6],[-.35,1.2],[1.15,.75]],[.15,.2,.25,.4])]
    count=0
    for pos,prior in grids:
        x,pr = np.array(pos),np.array(prior)
        d2 = np.sum((x[:,None,:]-x[None,:,:])**2,axis=-1)
        st = lambda v: np.sqrt(pr[:,None]*pr[None,:])*np.exp(-v*d2/2)
        for t in (.69,.87,.97):
            u=1/t
            a=t*u/(t+u)
            m,i=pointer_statistics(x,pr,a)
            h=-pr@np.log(pr)
            d=sqrt(u-a)-sqrt(t-a)
            root=psd_root(st(t))
            fid=np.trace(psd_root(root@st(u)@root)).real
            overlap_bound=exp(-d*d*m/2)
            assert 1+1e-9>=fid>=overlap_bound-2e-9
            assert m<=i/(2*a)+1e-8 and i<=h+1e-9
            geometric=.5*np.triu(np.sqrt(pr[:,None]*pr[None,:])*d2*np.exp(-a*d2/2),1).sum()
            assert m<=geometric+1e-8
            count+=1
    return count


def quantum_information(rho, derivative):
    eig, vec=np.linalg.eigh(rho)
    deriv=vec.conj().T@derivative@vec
    den=eig[:,None]+eig[None,:]
    ok=den>1e-13
    return np.sum(2*abs(deriv[ok])**2/den[ok])


def adaptive_check(v, stages=3, collect=False):
    # Weak noisy X/Y measurements generate classical histories used in later rotations.
    a=.45
    X=np.array([[0.,1.],[1.,0.]])
    Y=np.array([[0.,-1j],[1j,0.]])
    state=np.array([.6,.8j])
    leaves=[(np.outer(state,state.conj()),np.zeros((2,2),complex),0)]
    bound=0.
    inputs={}
    for k in range(stages):
        new=[]
        for rho,derivative,history in leaves:
            theta=.28+.19*k+.11*history
            U=np.array([[np.cos(theta),-np.sin(theta)],[np.sin(theta),np.cos(theta)]])
            rho=U@rho@U.T
            derivative=U@derivative@U.T
            weight=rho.trace().real
            z=.93+.12*k+.045*history
            points=np.array([[-z/2],[z/2]])
            prior=np.diag(rho).real/weight
            inputs[k,history]=(weight,points,prior)
            m,_=pointer_statistics(points,prior,a,order=56)
            bound+=weight*m/(v-a)
            diff=np.array([[0.,z*z],[z*z,0.]])
            kernel=np.exp(-v*diff/2)
            derivative=kernel*(derivative-rho*diff/2)
            rho=kernel*rho
            axis=Y if (history+k)%2 else X
            for sign in (1,-1):
                op=psd_root((np.eye(2)+sign*.53*axis)/2)
                new.append((op@rho@op,op@derivative@op,2*history+(sign<0)))
        leaves=new
    assert abs(sum(r.trace().real for r,_,_ in leaves)-1)<1e-12
    qfi=sum(quantum_information(r,d) for r,d,_ in leaves)
    assert 0<qfi<bound
    return (qfi,bound,inputs) if collect else (qfi,bound)



def cross_risks(actual_inputs, design_inputs, a, stages):
    nodes, weights = normal_nodes(1, 64)
    moments = np.zeros(3)
    for key, (branch_weight, positions, priors) in actual_inputs.items():
        design = design_inputs[key][2]
        for x, probability in zip(positions, priors):
            y = x + nodes/(2*sqrt(a))
            score = np.log(design) - 2*a*(y-positions.T)**2
            post = np.exp(score-score.max(axis=1,keepdims=True))
            post /= post.sum(axis=1,keepdims=True)
            error = x[0]-(post@positions)[:,0]
            for index, power in enumerate((2,4,6)):
                moments[index] += branch_weight*probability*(weights@error**power)/stages
    return moments


def physical_endpoint_checks():
    t = .97
    u = 1/t
    a = 1/(t+u)
    n = 3
    _, _, actual = adaptive_check(t,collect=True)
    phys = cross_risks(actual, actual, a, n)
    assert phys[2] <= 960*(1/(4*a))**3
    assert phys[1] <= sqrt(phys[0]*phys[2])
    for v in (t, (t+u)/2, u):
        _, _, path = adaptive_check(v, collect=True)
        best = cross_risks(path,path,a,n)[0]
        old = cross_risks(path,actual,a,n)[0]
        second_likelihood = (1-(v/t-1)**2)**(-n/2)
        assert best <= old+1e-11 and old <= sqrt(second_likelihood*phys[1])+1e-11
    return n

def packet_matrix(rho,levels,s,z,t):
    i={n:j for j,n in enumerate(levels)}
    out=np.zeros((len(levels),len(levels)),complex)
    for j in range(min(levels)-1,max(levels)+1):
        g=exp(-(s+j*z)**2/(2*t))/sqrt(2*pi*t)
        for m,n in product(range(2),repeat=2):
            if j+m in i and j+n in i:
                out[i[j+m],i[j+n]]+=g*exp(-t*z*z*(m-n)**2/2)*rho[m,n]
    return out


def packet_branch_checks():
    rng=np.random.default_rng(3819); levels=list(range(-2,4)); N=len(levels)
    X=np.array([[0.,1.],[1.,0.]])
    parity=np.diag([(-1.)**n for n in levels]); flip=np.eye(N)[::-1]; Z=np.diag([1.,-1.])
    raw=rng.normal(size=(2,2))+1j*rng.normal(size=(2,2));rho=raw@raw.conj().T
    z=1.5; t=.93;s=.24
    phys=lambda r,offset:packet_matrix(r,levels,offset,z,t)
    assert np.allclose(phys(X@rho@X,s),flip@phys(rho,-s)@flip)
    assert np.allclose(phys(Z@rho@Z,s),parity@phys(rho,s)@parity)
    basis=np.eye(2)
    choi=np.block([[phys(np.outer(u,v),s)/2 for v in basis] for u in basis])
    bell=np.array([[1,0,0,1],[1,0,0,-1],[0,1,1,0],[0,1,-1,0]])/sqrt(2)
    l=exp(-z*z/(2*t)); c=exp(-t*z*z/2); E=exp(z*s/t)
    K=(c-l)*(1+1/l)/((1-c)*(1-l))
    # A matched single-edge outcome and its product with single-level measurements.
    A=np.diag(np.sqrt([1,1/E]));B=np.zeros((2,N))
    B[0,levels.index(0)]=1/sqrt(E);B[1,levels.index(1)]=1
    positive=0; cases=0
    for n in (1,2):
        if n==1: raw_state=choi;aa=A;bb=B
        else:
            raw_state=np.kron(choi,choi).reshape(2,N,2,N,2,N,2,N).transpose(0,2,1,3,4,6,5,7).reshape(4*N*N,4*N*N)
            aa=np.kron(A,[[1,0]])
            row=np.eye(N)[[levels.index(0)]]
            bb=np.kron(B,row)
        for k in range(42):
            if k==0: a,b=aa,bb
            else:
                a=rng.normal(size=aa.shape)+1j*rng.normal(size=aa.shape)
                b=rng.normal(size=bb.shape)+1j*rng.normal(size=bb.shape)
            f=np.kron(a,b)
            out=f@raw_state@f.conj().T
            probs=np.real(np.diag(bell@out@bell.T))
            advantage=2*max(probs)-sum(probs)
            positive+=advantage>1e-12
            assert advantage<=2*min(probs)*((1+K)**n-1)+1e-10
            cases+=1
    assert positive>=2
    # Diagonal balance identity used by the proof, with exact Gaussian ratios.
    for l0,e0 in product((Rat(1,3),Rat(2,5)),(Rat(3,4),Rat(1),Rat(5,4))):
        g=lambda j:l0**(j*j)/e0**j
        ej=lambda j:e0/l0**(2*j)
        for j in range(-5,6):
            for u in (0,1):
                lhs=sum(g(j-b)*ej(j-b)**(u-b) for b in (0,1))
                assert lhs==(1+1/l0)*g(j-u)
    return cases,positive


if __name__=="__main__":
    print("Gaussian overlap, information and distance-enumerator tests:",parallel_checks())
    for v in (.68,.8,.95,1.04,1.19):
        q,b=adaptive_check(v)
        print(f"Adaptive three-use QFI at v={v:.2f}: {q:.7f}, upper bound {b:.7f}")
    print("Physical-estimator transport checked at",physical_endpoint_checks(),"points on a feedback-noise path.")
    cases,pos=packet_branch_checks()
    print(f"Two Pauli covariances, 132 exact diagonal identities and {cases} complex local branches ({pos} positive) checked.")
    t=.99; u=1/t; hit=.1
    entropy=-2*log(1-hit)/(u-t)**2
    adaptive=2*asin(sqrt(hit))**2/(u-t)**2
    dimension=ceil(.5*(.9*log(1.8)+.1*log(.2))/(t-1-log(t)))
    prior=np.array([.5,.5]); z=1.5
    _,info=pointer_statistics(np.array([[-z/2],[z/2]]),prior,.5,order=96)
    print(f"90% fidelity on half the attempts at t=.99: {entropy/log(2):.6f} parallel bits, {adaptive/log(2):.6f} adaptive path bits, {dimension} active position dimensions for an ideal constellation.")
    print(f"Binary-input Gaussian capacity at z=1.5 and a=0.5: {info/log(2):.8f} bits per symbol.")

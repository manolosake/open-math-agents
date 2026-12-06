"""Finite checks for collective qubit codes in the permutation-symmetric space.

Run with Python 3 and NumPy. The exact part uses fractions and binomial sums.
The matrix test applies the depolarizing maps site by site in the full space.
"""
from fractions import Fraction as Q
from math import comb, factorial, sqrt

import numpy as np


def eigenmasses(n, k, z):
    """Mass in spin (n-k)/2+r after a spin-k/2 receiver record."""
    norm = Q(n+1) * ((1+z)**(k+1)-1) / z
    answer = []
    for r in range(k+1):
        ell = k-r
        eig = sum(comb(ell, h) * z**h * Q(comb(n+r+1, h), comb(n, h))
                  for h in range(ell+1))
        answer.append((n-k+2*r+1)*eig/norm)
    return answer


def aligned_masses(n, k):
    # Twirl an aligned pair of conjugate condensates; the traces are binomial ratios.
    return [Q(n-k+2*r+1, n+r+1)*Q(comb(k,r), comb(n+r,r))
            for r in range(k+1)]


def schur_weights(n, lam):
    a, b = (1+lam)/2, (1-lam)/2
    q = b/a
    return [(comb(n,j)-(comb(n,j-1) if j else 0))*a**(n-j)*b**j
            * (1-q**(n-2*j+1))/(1-q) for j in range(n//2+1)]


def wave_block(n, j, lam):
    k = n-2*j
    a, b = (1+lam)/2, (1-lam)/2
    q = b/a
    h0 = q + 2*lam*j/(n*a)
    h1 = q + 2*lam*(j+1)/(n*a) + lam**2*k/(n*a*b)
    w = lam*sqrt(k/n)/a
    return np.array([[1,0,0,w],[0,q,0,0],[0,0,h0,0],[w,0,0,q*h1]])


def depolarize_sites(matrix, n, lam):
    state = matrix.reshape((2,)*(2*n))
    for i in range(n):
        first = np.moveaxis(state, (i,n+i), (0,1))
        marginal = first[0,0] + first[1,1]
        first = lam*first
        for v in (0,1):
            first[v,v] += (1-lam)*marginal/2
        state = np.moveaxis(first,(0,1),(i,n+i))
    return state.reshape(2**n,2**n)


def check_matrices():
    trials = 0
    for n in range(2,7):
        dim = 2**n
        vac = np.eye(dim)[0]
        wave = np.array([int(i.bit_count()==1) for i in range(dim)])/sqrt(n)
        # Columns span the highest states of every copy of every spin irrep.
        lowering = sum(np.kron(np.kron(np.eye(2**j), np.array([[0.,1.],[0.,0.]])),
                               np.eye(2**(n-j-1))) for j in range(n))
        for lam in (.34, .5, .64):
            a,b = (1+lam)/2,(1-lam)/2
            matrices = [depolarize_sites(np.outer(i,j),n,lam) for i,j in
                        ((vac,vac),(vac,wave),(wave,vac),(wave,wave))]
            for j in range((n-1)//2+1):
                idx = [i for i in range(dim) if i.bit_count()==j]
                _, sing, vh = np.linalg.svd(lowering[:,idx],full_matrices=False)
                high = np.eye(dim)[:,idx] @ vh[sing<1e-9].T
                assert high.shape[1]==comb(n,j)-(comb(n,j-1) if j else 0)
                for v in high.T:
                    plane = np.column_stack((v,lowering.T@v/sqrt(n-2*j)))
                    small = [plane.T @ m @ plane for m in matrices]
                    block = np.block([[small[0],small[1]],[small[2],small[3]]])
                    np.testing.assert_allclose(block/(a**(n-j)*b**j),wave_block(n,j,lam),
                                               rtol=0,atol=1e-12)
                    trials += 1
    return trials


def check_symmetric_spectra():
    # Assemble the conditional operator in number bases by explicit contraction.
    cases = 0
    for n in range(1,9):
        for k in range(n+1):
            for z in (Q(1),Q(3,2),Q(2),Q(5,2)):
                masses = eigenmasses(n,k,z)
                assert min(masses)>0 and sum(masses)==1
                sep = aligned_masses(n,k)
                assert min(sep)>0 and sum(sep)==1
                dim = (k+1)*(n+1)
                operator = np.eye(dim)
                product = np.eye(dim)
                for h in range(1,k+1):
                    kl,nl = k-h+1,n-h+1
                    contraction = np.zeros((kl*nl,(kl+1)*(nl+1)))
                    for v in range(kl+1):
                        for w in range(nl+1):
                            col=v*(nl+1)+w
                            if v<kl and w<nl:
                                contraction[v*nl+w,col]=sqrt((kl-v)*(nl-w))
                            if v and w:
                                contraction[(v-1)*nl+w-1,col]=sqrt(v*w)
                    product = contraction@product
                    factor=float(z**h*Q(1,comb(n,h)*factorial(h)**2))
                    operator += factor*(product.T@product)
                eig=np.linalg.eigvalsh(operator/np.trace(operator))
                predicted=np.concatenate([np.repeat(float(v)/(n-k+2*r+1),n-k+2*r+1)
                                           for r,v in enumerate(masses)])
                np.testing.assert_allclose(eig,np.sort(predicted),atol=2e-13,rtol=0)
                cases+=1
    return cases


def check_physical_sector_states():
    trials = 0
    for n in range(1, 6):
        dim = 2**n
        weights = np.array([i.bit_count() for i in range(dim)])
        sym = np.column_stack([(weights == r) / sqrt(comb(n,r)) for r in range(n+1)])
        lowering = sum(np.kron(np.kron(np.eye(2**i), np.array([[0.,1.],[0.,0.]])),
                               np.eye(2**(n-i-1))) for i in range(n))
        for lam in (.2, .4, .5, .65):
            z = Q(str(2*lam/(1-lam)))
            choi = np.block([[depolarize_sites(np.outer(u,v),n,lam)/(n+1)
                              for v in sym.T] for u in sym.T])
            weights_by_spin = schur_weights(n,Q(str(lam)))
            for j in range(n//2+1):
                k = n-2*j
                idx = np.flatnonzero(weights == j)
                _, singular, vh = np.linalg.svd(lowering[:,idx],full_matrices=False)
                highest = np.eye(dim)[:,idx] @ vh[singular<1e-9].T
                columns = [highest[:,0]]
                for r in range(k):
                    columns.append(lowering.T @ columns[-1] / sqrt((r+1)*(k-r)))
                plane = np.kron(np.eye(n+1),np.column_stack(columns))
                sector = plane.T @ choi @ plane
                mass = np.trace(sector)
                np.testing.assert_allclose(mass*highest.shape[1],float(weights_by_spin[j]),atol=2e-13)
                eig = np.linalg.eigvalsh(sector / mass)
                predicted = np.concatenate([np.repeat(float(p)/(n-k+2*r+1),n-k+2*r+1)
                                             for r,p in enumerate(eigenmasses(n,k,z))])
                np.testing.assert_allclose(eig,np.sort(predicted),rtol=0,atol=2e-13)
                trials += 1
    return trials


def likelihood_and_examples():
    costs=[]
    for n in (16,64,256,1024):
        weights=schur_weights(n,Q(26,75))  # raw Bell fidelity 51 percent
        assert sum(weights)==1
        prob=sum(w for j,w in enumerate(weights) if 2*(n-2*j)>n)
        costs.append((n,float(prob)))
    lam=.6
    a,b=(1+lam)/2,(1-lam)/2
    q=b/a
    h0=1-lam**2/a
    h1=h0+lam**3/(a*b)
    w=lam*sqrt(lam)/a
    ell=sqrt(q/h0)
    success=(1-q)*(1+q+ell**2*(h0+q*h1))/2
    advantage=(1-q)*(ell*w-q)
    return costs,success,(1+advantage/success)/2


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print(f"{check_matrices()} projected physical matrices and {check_symmetric_spectra()} spectra passed.")
    print(f"{check_physical_sector_states()} Schur sectors agree with full channel Choi matrices.")
    probabilities,success,fidelity=likelihood_and_examples()
    print("Probability of a sector outside the separability guarantee at F=0.51:", probabilities)
    print("Spin-wave limit at F=0.70:",success,fidelity)

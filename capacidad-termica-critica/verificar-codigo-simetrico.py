"""Pruebas del filtro de polarización en el código simétrico."""
from fractions import Fraction as F
from itertools import product
from math import comb, sqrt
import numpy as np

I = np.eye(2)
X = np.array([[0,1],[1,0]])
Y = np.array([[0,-1j],[1j,0]])
Z = np.diag([1,-1])
axes = (X,Y,Z)
outcomes = []
for axis, op in enumerate(axes):
    eig, vecs = np.linalg.eigh(op)
    for j, sign in enumerate(eig):
        y = np.zeros(3)
        y[axis] = round(sign)
        outcomes.append((y, vecs[:,j]))


def tensor(items):
    a = np.ones(1)
    for b in items:
        a = np.kron(a,b)
    return a


def resource(n):
    c = np.zeros((n+1,2**n))
    for b in range(2**n):
        w = b.bit_count()
        c[w,b] = 1/sqrt((n+1)*comb(n,w))
    return c


def moments():
    for u0 in ((1,0,0),(1,1,1),(-2,5,3),(0,7,-5)):
        u = np.array(u0)/np.linalg.norm(u0)
        dist = [(float((1+np.dot(u,y))/6),y) for y,_ in outcomes]
        assert np.allclose(sum(p*y for p,y in dist)*3, u)
        assert np.isclose(sum(p*np.linalg.norm(3*y-u)**2 for p,y in dist), 8)
    count = 0
    for x,n in product((F(1,100),F(1,7),F(1,4)), range(1,48)):
        mean = sum(comb(n,t)*x**t*(1-x)**(n-t)*F(t,n-t+1) for t in range(n+1))
        assert mean == x*(1-x**n)/(1-x)
        count += 1
    return count


def tomography(n, t):
    m = n-t
    c = resource(n).reshape(n+1,2**m,2**t)
    prob = err = number = 0.
    for record in product(range(6),repeat=m):
        b = tensor(outcomes[j][1] for j in record)
        a = np.einsum('rij,i->rj', c,b.conj())/sqrt(3**m)
        p = np.linalg.norm(a)**2
        raw = sum((outcomes[j][0] for j in record), np.zeros(3))
        hat = raw/np.linalg.norm(raw) if np.any(raw) else np.array([0,0,1])
        _,vec = np.linalg.eigh(sum(h*s for h,s in zip(hat,axes)))
        v = vec[:,1]
        good = np.linalg.norm(a@tensor([v]*t).conj())**2
        prob += p
        err += p-good
        project = np.outer(v,v.conj())
        for i in range(t):
            ops = [I]*t
            ops[i] = I-project
            # rho of the surviving physical qubits is a.T @ a.conj().
            rho = a.T@a.conj()
            number += np.trace(rho@tensor(ops)).real
    assert abs(prob-1)<1e-12
    assert -.00000001 < err <= number+1e-10 <= 9*t/(m+1)+1e-9
    return err,number


def branch_test():
    for element in (I,X,Y,Z):
        out = sum(np.vdot(v,element@v)*np.outer(v,v.conj())/3 for _,v in outcomes)
        assert np.allclose(out, element/3+np.trace(element)*I/3)
    tests = 0
    for n in range(1,6):
        for t in range(n+1):
            tomography(n,t)
            tests += 1
    return tests


if __name__=='__main__':
    print(moments(), 'identidades binomiales exactas y momentos de cuatro direcciones.')
    print(branch_test(), 'ensayos de tomografía sobre el Choi simétrico completo.')

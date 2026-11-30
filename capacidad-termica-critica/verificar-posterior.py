"""Información de la amplitud común después del éxito. Usa sólo fracciones."""
from pathlib import Path
from runpy import run_path
from fractions import Fraction as F
from math import comb,factorial

opt=run_path(str(Path(__file__).with_name("verificar-optica.py")))
for N in (F(1,4),F(1),F(3,2),F(4)):
    gamma=2+1/N
    for k in (1,2,3,4,6,8,16):
        def mom(j,r):
            return sum(F(comb(j,i)*factorial(i+r),k**i)*N**(i+r)/(1+2*N)**(i+r+1)
                       for i in range(j+1))
        p=mom(2*k,0)
        fisher=(gamma**2*mom(2*k,1)-4*gamma*mom(2*k-1,1)+4*mom(2*k-2,1))/p
        slope=mom(2*k-2,0)/(p*N)
        assert 0<=fisher<gamma and 2*N*slope==gamma-fisher
        if k<=8:
            pf,_,_,d=opt["filtro"](N,k,N)
            assert pf==p and d/p==slope
print("28 identidades exactas de Fisher, con contraste en Fock para 24 de ellas.")

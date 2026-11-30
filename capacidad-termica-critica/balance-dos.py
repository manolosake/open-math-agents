from pathlib import Path
from runpy import run_path
from fractions import Fraction as F
p=Path(__file__).resolve().parent
x=run_path(str(p/'reacciones-exactas.py'))
b=x['leer']('certificado-marcos.json')
r=x['leer']('certificado-flujo.json')
v=[]
for i,action in enumerate([dict(q,origen=j) for j,q in enumerate(b['filas'])]+r['reacciones']):
    inp,out=x['fisica'](b,action,'entradas' in action)
    costo=sum(c*a*a for _,c,a in inp)
    v.append(sum(c*a*a for _,c,a in out)/costo)
print('Eficiencia cuadrática mínima y máxima',float(min(v)),float(max(v)))
print('Mayor entre las reacciones cruzadas',float(max(v[len(b['filas']):])))
assert max(v)<F(4162,10000)

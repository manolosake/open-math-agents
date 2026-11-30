"""Recalcula los datos racionales del cuaderno e imprime un certificado JSON."""
from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from math import comb
from pathlib import Path
import json


def cargar(nombre):
    ruta=Path(__file__).with_name(nombre+".py")
    spec=spec_from_file_location(nombre,ruta)
    mod=module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


s=cargar("buscar-sectores")
espin=cargar("filtro-espin")
m=s.m
num,den=m.contraste(F(1))
coefs,_=m.coef_enteros(num)
def transportar(c):
    n=len(c)-1
    return [sum(c[j]*comb(n-j,i-j) for j in range(i+1)) for i in range(n+1)]
bern=transportar(coefs)
assert bern==[-5032,-8545,-3309,2410,2873,945,98]
assert all(x>0 for x in transportar(m.coef_enteros(den)[0]))
a,b=F(58336979,10**8),F(58336986,10**8)
assert m.evaluar(num,a)<0<m.evaluar(num,b)
casos=[(3,(2,1),F(584,1000)),(4,(2,2),F(286,1000)),
       (5,(3,2),F(427,1000)),(6,(3,3),F(220,1000))]
filas=[]
for n,forma,u in casos:
    datos=s.tabla(n)
    f=s.caracter(forma,(1,)*n)
    p,w=s.registro(datos,n,forma,u)
    assert p>0 and f*w>p
    if n==3:
        pp,ww=s.registro(datos,n,forma,F(0))
        assert (pp,ww/pp)==(F(365,1064),F(598,1825))
        assert s.registro(datos,n,forma,F(1))==(F(4,7),F(4,7))
    filas.append({"n":n,"forma":forma,"dimension":f,"u":str(u),
                  "masa":str(p),"solapamiento_sin_normalizar":str(w),
                  "fidelidad":str(w/p),"exceso_firmado":str(f*w-p)})
q=espin.pesos(F(0))
dq=espin.derivada_en_cero((F(1,3),)*3)
g=(2*dq[0]-sum(dq))/sum(q)
assert (8*sum(q),g)==(F(13,81),F(24,13))
salida={"casos_opticos":filas,
        "numerador_tres":coefs,"transformado_tres":bern,"raiz_entre":[str(a),str(b)],
        "cuatro_qubits":{"masa_en_cero":str(8*sum(q)),"ganancia":str(g),
                         "bell_condicional":[str(v/sum(q)) for v in q]}}
print(json.dumps(salida,indent=2,ensure_ascii=False))

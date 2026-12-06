"""Contrasta la rama de sonda por caracteres y etiquetas físicas completas."""
import argparse
from fractions import Fraction as Q
from itertools import product
import json
from math import prod
from pathlib import Path
from runpy import run_path


def symplectic(a,b):
    x = (a & (b >> 1)) ^ (b & (a >> 1))
    return (x & 0x555).bit_count() & 1


def character(rows, letter):
    return prod(sum((-1)**symplectic((letter >> (2*i)) & 3, e)*p for e,p in enumerate(row))
                for i,row in enumerate(rows))


def probability(rows, first, second, b, c):
    g,h=first,second
    normalizer=prod(map(sum,rows))
    signed = (normalizer + (-1)**b*character(rows,g) +
              (-1)**c*character(rows,h) + (-1)**(b+c)*character(rows,g^h))
    return Q(signed,4*normalizer)


def product_results(map1,map2,map3,maps4,rows,amps,b,c):
    by_flag={}
    sum_weight=0
    for word in product(range(4),repeat=5):
        raw=sum(e << (2*i) for i,e in enumerate(word[:4]))
        i,e1=map1[raw]
        if i!=b:
            continue
        i,e2=map2[e1]
        if i!=c:
            continue
        mass=prod(row[i] for row,i in zip(rows,word))
        der=mass*sum(a if d==0 else -a for a,d in zip(amps,word))
        sum_weight+=mass
        j,e3=map3[e2+(word[4]<<4)]
        if maps4[j] is None:
            continue
        k,e4=maps4[j][e3]
        out,grad=by_flag.setdefault((j,k),([0]*4,[0]*4))
        out[e4]+=mass
        grad[e4]+=der
    return sum_weight,by_flag


def inspect(root,path):
    module=run_path(str(Path(__file__).resolve().parent/"verificar-sondas-posteriores.py"))
    eng,old,types=module["setup"](root)
    locc=eng["pauli"]
    permutations=eng["permutaciones"]
    cert=json.loads(path.read_text())
    tests=0
    for rule in cert["reglas"]:
        if "sonda_primera" not in rule:
            continue
        prefix=rule["sonda_primera"]
        mapping=locc["parity_map"](4,prefix)
        rows=[(10000,*(types[i]["z"][k] for k in permutations[f]))
              for i,f in zip(rule["entradas"],rule["marcos"])]
        state=module["four_inputs"](eng,types,rule)
        for b,(g,child0,child1) in enumerate(rule["sonda_ramas"]):
            mapping2=locc["parity_map"](3,g)
            lifted=0
            for position in range(8):
                if mapping2[mapping[1<<position][1]][0]:
                    lifted|=1<<(position^1)
            assert lifted and symplectic(lifted,prefix)==0
            assert all(symplectic(lifted,label)==mapping2[key][0]
                       for label,(_,key) in enumerate(mapping))
            mid=locc["project"](state,4,prefix,b)
            for c,child in enumerate((child0,child1)):
                if not isinstance(child,dict) or "sonda" not in child:
                    continue
                typ,frame,amp,next_pauli,follow0,follow1=child["sonda"]
                row=(10000,*(types[typ]["z"][k] for k in permutations[frame]))
                spent,bins=product_results(mapping,mapping2,locc["parity_map"](3,next_pauli),
                                          [locc["parity_map"](2,v) if v else None for v in (follow0,follow1)],
                                          rows+[row],rule["amp"]+[amp],b,c)
                predicted=probability(rows,prefix,lifted,b,c)
                assert predicted==Q(spent,20000**5)
                pair=locc["project"](mid,3,g,c)
                assert predicted==Q(sum(pair[0]),20000**4)
                final3=module["attach"](pair,row,amp)
                for (u,v),actual in bins.items():
                    after=locc["project"](final3,3,next_pauli,u)
                    assert actual==locc["project"](after,2,(follow0,follow1)[u],v)
                tests+=1
                print("Síndrome",str(b)+str(c),"sonda",typ,"probabilidad",str(predicted),
                      "aproximadamente",f"{float(predicted):.9f}",
                      "frecuencia",rule["frecuencia"])
    assert tests
    print("Ramas de consumo y polinomios contrastados:",tests)


if __name__=="__main__":
    here=Path(__file__).resolve().parent
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificado",nargs="?",type=Path,default=here/"certificado-sondas.json")
    p.add_argument("--base",type=Path,default=here)
    args=p.parse_args()
    inspect(args.base,args.certificado)

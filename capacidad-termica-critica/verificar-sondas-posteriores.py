"""Verifica reglas LOCC con una entrada elegida después de dos síndromes."""
import argparse
from fractions import Fraction as Q
import json
from math import prod
from pathlib import Path
from runpy import run_path


def setup(root):
    engine = run_path(str(root / "reacciones-exactas.py"))
    old = run_path(str(root / "certificar-precios.py"))
    frames = engine["leer"]("certificado-marcos.json")["filas"]
    return engine, old, frames


def four_inputs(engine, frames, rule):
    ids = rule["entradas"]
    amps, bases = rule["amp"], rule["marcos"]
    assert rule["n"] == len(ids) == len(amps) == len(bases) == 4
    assert all(type(j) is int and 0 <= j < len(frames) for j in ids)
    assert all(type(a) is int and a > 0 for a in amps)
    assert all(type(f) is int and 0 <= f < 6 for f in bases)
    rows = [(10000, *(frames[j]["z"][k] for k in engine["permutaciones"][f]))
            for j, f in zip(ids, bases)]
    mass, deriv = [], []
    for i in range(256):
        word = [i >> (2*k) & 3 for k in range(4)]
        p = prod(row[e] for row,e in zip(rows,word))
        score = sum(a if e == 0 else -a for a,e in zip(amps,word))
        mass.append(p)
        deriv.append(p*score)
    assert sum(mass) == 20000**4 and sum(deriv) == 0
    return mass, deriv


def attach(state, extra_row, amplitude):
    old_p, old_d = state
    p = [v*w for w in extra_row for v in old_p]
    d = [w*(grad + v*(amplitude if e == 0 else -amplitude))
         for e,w in enumerate(extra_row) for v,grad in zip(old_p,old_d)]
    return p,d


def physically_possible(engine, old, frames, rule):
    """Return rational consumption, then (frequency, derivative, error profile)."""
    n,den = rule["n"], rule["den"]
    ids, amps = rule["entradas"],rule["amp"]
    assert type(den) is int and den > 0
    assert all(type(j) is int and 0 <= j < len(frames) for j in ids)
    assert all(type(a) is int and a > 0 for a in amps)
    initial = [(i,Q(1,n),Q(a,den)) for i,a in zip(ids,amps)]
    shapes = [frames[i]["z"] for i in ids]
    if "sonda_primera" not in rule:
        assert n in (2,3,4) and den == max(amps)
        if "primero_tres" in rule:
            leaves = old["three_pair_leaves"](engine,rule,shapes,amps)
        elif "primero" in rule:
            leaves = old["partial_prefix_leaves"](engine,rule,shapes,amps)
        else:
            leaves = engine["hojas"](rule,shapes,amps)
        return initial, [(p,g*Q(100,den),w) for p,g,w in leaves]

    assert n == 4
    first = rule["sonda_primera"]
    assert type(first) is int and 0 < first < 256
    programs = rule["sonda_ramas"]
    assert len(programs) == 2
    first_state = four_inputs(engine,frames,rule)
    norm = n * sum(first_state[0])
    project, evaluate, terminal = (engine["pauli"][k] for k in ("project","evaluate","terminal"))
    leaves = []
    optional = 0
    for bit,(second, left, right) in enumerate(programs):
        assert type(second) is int and 0 < second < 64
        mid = project(first_state,4,first,bit)
        for syn,plan in enumerate((left,right)):
            state = project(mid,3,second,syn)
            p = Q(sum(state[0]),norm)
            if isinstance(plan,int):
                assert 0 <= plan < 16
                leaves.extend(evaluate(plan,state,p,"").values())
                continue
            if set(plan) == {"reunir"}:
                leaves.extend(evaluate(plan["reunir"],state,p,"").values())
                continue
            assert set(plan) == {"sonda"}
            j,frame,amp,third,follow0,follow1 = plan["sonda"]
            assert all(type(z) is int for z in plan["sonda"])
            assert 0 <= j < len(frames) and 0 <= frame < 6 and amp > 0
            assert 0 < third < 64 and 0 <= follow0 < 16 and 0 <= follow1 < 16
            optional += 1
            initial.append((j,p,Q(amp,den)))
            row = (10000, *(frames[j]["z"][i] for i in engine["permutaciones"][frame]))
            updated = attach(state,row,amp)
            assert sum(updated[0]) == 20000*sum(state[0])
            for b,follow in enumerate((follow0,follow1)):
                if not follow:
                    continue
                next_state = project(updated,3,third,b)
                for final_bit in (0,1):
                    final = project(next_state,2,follow,final_bit)
                    branch = terminal(final,Q(sum(final[0]),norm*20000))
                    if branch is not None:
                        leaves.append(branch)
    assert optional > 0 and Q(1) < sum(p for _,p,_ in initial) <= Q(5,4)
    assert sum(p for p,_,_ in leaves) <= Q(1,4)
    return initial, [(p,g/den,w) for p,g,w in engine["arbol"]["reunir"](leaves)]


def audit(root, certificate):
    engine, old, frames = setup(root)
    catalog = json.loads(certificate.read_text(encoding="utf-8"))
    s = Q(*catalog["exponente"])
    older = Q(61000795,16777216)
    assert 2 < s < older
    bits = s.denominator.bit_length()-1
    assert s.denominator == 2**bits
    scales = list(map(lambda u:Q(*u),catalog["relojes"]["unidades"]))
    forward = Q(*catalog["relojes"]["factor"])
    assert len(scales)==len(frames) and all(u>0 for u in scales) and forward>=Q(101,100)
    freqs = catalog["frecuencias_base"]
    assert len(freqs)==len(frames)
    base = [dict(r,entradas=[i]*r["n"],amp=[100]*r["n"],den=100,frecuencia=f)
            for i,(r,f) in enumerate(zip(frames,freqs))]
    balance = [Q(0) for _ in frames]
    optional, branches, counted = 0, 0, 0
    min_forward = None
    for rule in base+catalog["reglas"]:
        frequency = rule["frecuencia"]
        assert type(frequency) is int and frequency>0
        uses, leaves = physically_possible(engine,old,frames,rule)
        assert len(rule["destinos"])==len(leaves)
        optional += "sonda_primera" in rule
        next_scale = max(alpha/scales[i] for i,_,alpha in uses)
        for i,p,alpha in uses:
            assert p>0
            _, y = engine["potencia"](alpha,s.numerator,bits)
            balance[i]-=frequency*p*y
        for (p,g,shape), j in zip(leaves,rule["destinos"]):
            assert p>0 and g>0 and min(shape)>0 and sum(shape)==1
            assert type(j) is int and -1<=j<len(frames)
            if j<0:
                continue
            beta = engine["arbol"]["ganancia"](g,shape,frames[j]["z"])
            ratio=beta/(scales[j]*next_scale)
            assert ratio>=forward,(j,ratio)
            min_forward=ratio if min_forward is None else min(min_forward,ratio)
            z,_=engine["potencia"](beta,s.numerator,bits)
            balance[j]+=frequency*p*z
            branches+=1
            counted+=len(uses)
    assert optional>0 and min(balance)>0
    return dict(tipos=len(frames),reglas=len(base)+len(catalog["reglas"]),
                reglas_sonda=optional,salidas=branches,relaciones=counted,
                saldo_inferior=int(min(balance)),avance=str(min_forward),
                exponente=[s.numerator,s.denominator],decimal=f"{float(s):.14f}",
                mejora=f"{float(older-s):.12f}")


def main():
    if not __debug__:
        raise SystemExit("Ejecuta sin -O.")
    here=Path(__file__).resolve().parent
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--base",type=Path,default=here)
    p.add_argument("certificado",type=Path,nargs="?",default=here/"certificado-sondas.json")
    cfg=p.parse_args()
    print(json.dumps(audit(cfg.base,cfg.certificado)))


if __name__ == "__main__":
    main()

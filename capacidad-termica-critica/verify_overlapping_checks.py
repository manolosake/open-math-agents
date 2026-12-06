"""Compare adaptive and fixed readouts after two overlapping three-site checks."""
from fractions import Fraction as Q
from functools import cache

import verify_syndrome_registers as pauli


def value(table):
    total = pauli.mass(table)
    top, derivative = max(table)
    if 2*top < total:
        return Q(0)
    assert 2*top == total
    weighted = max(0,2*derivative-sum(d for _,d in table))
    return Q(weighted**2,total)


def split_table(n, table, check):
    return tuple(pauli.child(table, side) for side in pauli.split(n,check))


def main():
    n = 5
    raw = pauli.raw(n)
    first,second = 7 << n, 28 << n
    physical = pauli.split(n,first)
    logical = next(i for i,pair in enumerate(physical[0]) if pair[0] == second)
    prefixes = [branch for side in physical
                for branch in split_table(4,pauli.child(raw,side),logical)]
    # Compute the four physical record probabilities independently from bit errors.
    flags = [0]*4
    for mask in range(32):
        i = ((mask&7).bit_count()%2)*2+(mask&28).bit_count()%2
        flags[i] += 2**(5-mask.bit_count())
    assert [Q(pauli.mass(t),6**5) for t in prefixes]==[Q(x,3**5) for x in flags]

    @cache
    def final_values(table):
        return tuple(sum(map(value,split_table(2,table,check))) for check in range(1,16))

    adaptive={}
    by_third=[]
    for q in range(1,64):
        branches=[split_table(3,t,q) for t in prefixes]
        scores=[sum(max(final_values(side)) for side in pair) for pair in branches]
        adaptive[q]=scores
        by_third.append(sum(scores))
    independent=sum(max(adaptive[q][i] for q in adaptive) for i in range(4))
    same_third=max(by_third)
    # A constant third and fourth physical Clifford frame can still correct the output label.
    both_fixed=max(sum(final_values(side)[a] for t in prefixes
                       for side in split_table(3,t,q))
                   for q in range(1,64) for a in range(15))
    assert independent>=same_third>=both_fixed
    normalized = tuple(v/6**5 for v in (both_fixed,same_third,independent))
    assert normalized == (Q(4,5),Q(736,585),Q(42532,33345))
    # Validate the optimal adaptive tree by summing the 1,024 original Bell words.
    @cache
    def decoded(n, check):
        return {w:(sign,label) for sign,side in enumerate(pauli.split(n,check))
                for label,pair in enumerate(side) for w in pair}
    third = [max(adaptive,key=lambda j:adaptive[j][i]) for i in range(4)]
    fourth = {}
    for i,t in enumerate(prefixes):
        for sign,side in enumerate(split_table(3,t,third[i])):
            scores=final_values(side)
            fourth[i,sign]=1+max(range(15),key=scores.__getitem__)
    leaves = {}
    for word in range(4**5):
        weight=((word&31)|(word>>5)).bit_count()
        mass=3**(5-weight)
        u,label=decoded(5,first)[word]
        v,label=decoded(4,logical)[label]
        i=2*u+v
        s,label=decoded(3,third[i])[label]
        k,label=decoded(2,fourth[i,s])[label]
        leaf=leaves.setdefault((i,s,k),[[0,0] for _ in range(4)])
        leaf[label][0]+=mass
        leaf[label][1]+=mass*(5-2*weight)
    assert sum(value(leaf) for leaf in leaves.values())==independent
    for i,t in enumerate(prefixes):
        q=max(adaptive,key=lambda j:adaptive[j][i])
        print(f"Records {i//2}{i%2}: probability {Q(pauli.mass(t),6**5)}, "
              f"optimal conditional squared-advantage coefficient {adaptive[q][i]/pauli.mass(t)}.")
    print("Both checks fixed, fixed third, fully adaptive:",
          *(str(v/6**5) for v in (both_fixed,same_third,independent)))


if __name__ == "__main__":
    main()

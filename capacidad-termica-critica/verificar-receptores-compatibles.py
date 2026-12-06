"""Verifica el reparto de receptores, la probabilidad predictiva y la monogamia."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product


def replies(label, prefix):
    if not prefix:
        return label % 3
    if len(prefix) == 1:
        return (label // 2 + prefix[0]) % 3
    return label // 4


def predictor(value, prefix):
    if not prefix:
        return (Q(1, 3), Q(1, 6), Q(1, 2))[value]
    if len(prefix) == 1:
        shift = (value-prefix[0]) % 3
        return (Q(1, 2), Q(1, 3), Q(1, 6))[shift]
    return Q(1, 2)


def path(labels, winner):
    active = list(range(len(labels)))
    prefix = ()
    predicted = Q(1)
    cells = []
    for _ in range(3):
        y = replies(labels[winner], prefix)
        predicted *= predictor(y, prefix)
        active = [i for i in active if replies(labels[i], prefix) == y]
        cells.append(tuple(active))
        prefix += (y,)
    return prefix, tuple(cells), predicted


def verify_predictor():
    laws = [
        (Q(1, 2), (0, 1, 2, 3, 4, 5, 6, 7)),
        (Q(1, 3), (0, 0, 0, 1, 1, 3, 5, 5)),
        (Q(1, 6), (0, 0, 1, 1, 2, 2, 4, 4)),
    ]
    k = len(laws[0][1])
    capital = Q(0)
    mean_inverse = Q(0)
    cases = []
    for mass, labels in laws:
        groups = defaultdict(list)
        for winner in range(k):
            y, cells, predicted = path(labels,winner)
            final = cells[-1]
            groups[y].append(winner)
            cap = Q(k,len(final))*predicted
            capital += mass*cap/k
            mean_inverse += mass/Q(k*len(final))
            cases.append((mass/k,predicted,len(final),cap))
        for y, group in groups.items():
            assert list(path(labels,group[0])[1][-1]) == group
        # En cada nodo, el cociente de las probabilidades tiene media <= 1.
        pending = [(tuple(range(k)),())]
        while pending:
            indices, prefix = pending.pop()
            if len(prefix)==3:
                continue
            cells = defaultdict(list)
            for i in indices:
                cells[replies(labels[i],prefix)].append(i)
            here = sum(Q(len(cell),len(indices))*predictor(y,prefix)/Q(len(cell),len(indices))
                       for y,cell in cells.items())
            assert here <= 1
            pending.extend((tuple(cell),prefix+(y,)) for y,cell in cells.items())
    assert capital <= 1
    for b in range(0,10):
        tail = sum(p for p,predicted,_,_ in cases if predicted < Q(1,2**b))
        observed = sum(p/still for p,predicted,still,_ in cases if predicted >= Q(1,2**b))
        assert observed<=Q(2**b,k)
        assert mean_inverse<=Q(2**b,k)+tail
    print(f"Factor esperado {capital}; promedio 1/M {mean_inverse}")


def columns(d,k,index):
    cols=[]
    for free in product(range(d), repeat=k-1):
        row=[]
        for symbol in range(d):
            bobs=list(free)
            bobs.insert(index,symbol)
            row.append((symbol,*bobs))
        cols.append(set(row))
    return cols


def verify_gram():
    for d,k in [(2,2),(2,3),(2,4),(3,3),(3,4)]:
        spaces = [columns(d,k,i) for i in range(k)]
        for i in range(k):
            for j in range(k):
                gram = [[len(a & b) for b in spaces[j]] for a in spaces[i]]
                if i==j:
                    assert all(w==(d if a==b else 0)
                               for a,row in enumerate(gram) for b,w in enumerate(row))
                else:
                    assert all(sum(row)==1 for row in gram)
                    assert all(sum(col)==1 for col in zip(*gram))
        print(f"Grams d={d}, receptores={k}, dimensión por columna={len(spaces[0])}")


def verify_labeled_pairs():
    for k,m in [(6,2),(8,2),(8,4),(9,3)]:
        # Las etiquetas se reparten entre los receptores, sin repetición.
        # Fijar una permutación es suficiente porque el índice activo es uniforme.
        labels = list(reversed(range(k)))
        for chosen in range(k):
            j = labels[chosen]
            first = j//m
            compatible = [r for r in labels if r//m==first]
            assert len(compatible)==m
            assert Q(k,len(compatible))*Q(m,k)==1
            assert compatible.count(j)==1
        print(f"Etiquetas k={k}, memoria={m}, grupos={k//m}")


if __name__ == "__main__":
    verify_predictor()
    verify_gram()
    verify_labeled_pairs()

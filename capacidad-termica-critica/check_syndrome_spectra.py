"""Independent physical-word and Pauli-character checks plus direct density matrices."""
from functools import cache
from itertools import product
from fractions import Fraction as Q
import json
from pathlib import Path
import numpy as np


def bracket(n, a, b):
    return sum(((a >> i & 1)*(b >> (i+n) & 1) + (b >> i & 1)*(a >> (i+n) & 1))
               for i in range(n)) % 2


@cache
def frame(n, h):
    # Recreate the bases specified in the decision-tree convention.
    words = range(1, 4**n)
    mate = next(w for w in words if bracket(n, w, h))
    excluded = [h, mate]
    xs, zs = [], []
    for a in words:
        if any(bracket(n, a, e) for e in excluded):
            continue
        b = next(w for w in words if bracket(n, w, a) and not any(bracket(n, w, e) for e in excluded))
        xs.append(a)
        zs.append(b)
        excluded += [a, b]
    return xs, zs


@cache
def character_matrix(n):
    return np.array([[1-2*bracket(n, i, j) for j in range(4**n)]
                     for i in range(4**n)], dtype=np.int64)


def prefix(word):
    v = sum((a & 1) << k for k, a in enumerate(word))
    v += sum((a >> 1) << (k+3) for k, a in enumerate(word))
    xs, zs = frame(3, 7)
    label = sum(bracket(3, v, z) << j for j, z in enumerate(zs))
    label += sum(bracket(3, v, a) << (j+2) for j, a in enumerate(xs))
    return bracket(3, v, 7), label


def follow(n, chars, tree, accepted):
    if tree is False or tree == "discard":
        return
    if n == 1:
        outcome = "advance" if tree is True else tree
        assert outcome in ("advance", "return")
        scaled = character_matrix(1) @ chars
        assert np.all(scaled % 4 == 0)
        masses, slopes = (scaled // 4).T
        top = int(masses.argmax())
        total = int(masses.sum())
        assert 2*masses[top] == total
        gain = Q(int(2*slopes[top]-slopes.sum()), total)
        assert gain >= (2 if outcome == "advance" else Q(10001, 10000))
        accepted.append((outcome, total, gain))
        return
    check, *branches = tree
    xs, zs = frame(n, check)
    lifts = [0]
    for w in xs+zs:
        lifts += [q ^ w for q in lifts]
    for sign, sub in enumerate(branches):
        flux = chars[lifts] + (1-2*sign)*chars[[v ^ check for v in lifts]]
        assert np.all(flux % 2 == 0)
        follow(n-1, flux//2, sub, accepted)


def rates(n, table, tree):
    accepted = []
    follow(n, character_matrix(n) @ table, tree, accepted)
    mass = int(table[:,0].sum())
    totals = tuple(Q(sum(p for label, p, _ in accepted if label == name), mass)
                   for name in ("advance", "return"))
    return totals, len(accepted)


def physical_pool():
    trees = json.loads(Path(__file__).with_name("syndrome-pooling-policy.json").read_text())
    recycled = json.loads(Path(__file__).with_name("syndrome-recycling-policy.json").read_text())
    lookup = {e: prefix(e) for e in product(range(4), repeat=3)}
    triples = np.zeros((2,16,2), dtype=np.int64)
    for e, (sign, label) in lookup.items():
        count = e.count(0)
        triples[sign,label] += [3**count,(2*count-3)*3**count]
    bins = np.zeros((2,2,256,2), dtype=np.int64)
    for e in product(range(4), repeat=6):
        a, left = lookup[e[:3]]
        b, right = lookup[e[3:]]
        label = (left & 3) + ((right & 3) << 2) + ((left >> 2) << 4) + ((right >> 2) << 6)
        identities = e.count(0)
        weight = 3**identities
        bins[a,b,label] += [weight, (2*identities-6)*weight]
    for (a,b), target, recovered in zip(((0,0),(0,1),(1,1)),
            (Q(3,14),Q(41,182),Q(0)), (Q(30,49),Q(16,91),Q(10,13))):
        table = bins[a,b]
        actual, leaves = rates(4, table, trees[f"{a}{b}"])
        assert actual == (target, 0)
        print(f"Decision tree {a}{b}: success {target}; accepted leaves {leaves}.")
        tree = recycled[f"{a}{b}"]
        if isinstance(tree, dict):
            left, right = tree["separate"]
            first = rates(2, triples[a], left)[0]
            second = rates(2, triples[b], right)[0]
            actual = tuple(i+j for i,j in zip(first, second))
        else:
            actual = rates(4, table, tree)[0]
        assert actual == (target, recovered)
        print(f"Recycling tree {a}{b}: advanced {actual[0]}, returned {actual[1]}.")


def pauli(n, e):
    d = 2**n
    v = np.arange(d)
    z = e >> n
    mat = np.zeros((d,d))
    mat[v ^ (e % d), v] = [(-1)**(int(i) & z).bit_count() for i in v]
    return mat


def random_space(rng, n, m):
    span = {0}
    chosen = []
    while len(chosen) < m:
        v = int(rng.integers(1,4**n))
        if v in span or any(bracket(n, w, v) for w in chosen):
            continue
        span |= {s ^ v for s in span}
        chosen.append(v)
    return chosen, sorted(span)


def spectrum_checks():
    rng = np.random.default_rng(20261202)
    count = 0
    for n in (1,2,3):
        d = 2**n
        bell = np.array([pauli(n, e).T.reshape(-1)/np.sqrt(d) for e in range(4**n)])
        for m in range(n+1):
            for x in (.013, .17, .53):
                signs, space = random_space(rng,n,m)
                p, signed = [], []
                for e in range(4**n):
                    flips, phases = e % d, e >> n
                    ident = n-(flips | phases).bit_count()
                    antisym = (flips & phases).bit_count()
                    p.append(((1+x)/2)**ident * ((1-x)/6)**(n-ident))
                    signed.append((-x/2)**antisym * ((2+x)/6)**(n-antisym))
                state = (bell.T*np.array(p)) @ bell
                for h in signs:
                    u = np.kron(pauli(n,h), np.eye(d))
                    state = (state+u@state@u.T)/2
                pt = state.reshape(d,d,d,d).transpose(0,3,2,1).reshape(d*d,d*d)
                expected = np.mean([[signed[e ^ s] for e in range(d*d)] for s in space],axis=0)
                real = np.linalg.eigvalsh(pt)
                np.testing.assert_allclose(np.sort(expected),real,atol=1e-12)
                mask_p = np.mean([[p[e ^ s] for e in range(d*d)] for s in space],axis=0)
                np.testing.assert_allclose(np.sort(mask_p),np.linalg.eigvalsh(state),atol=1e-12)
                np.testing.assert_allclose(sum(abs(v) for v in signed),(1+x)**n,atol=1e-12)
                count += 1
    print(f"{count} directly pinched quantum matrices agree with both quotient spectra.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    physical_pool()
    spectrum_checks()

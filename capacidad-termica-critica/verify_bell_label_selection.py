"""Exact and numerical checks for selecting Bell labels. Requires NumPy."""
from fractions import Fraction as Q
from itertools import product
from math import comb, erfc, exp, log2

import numpy as np


def binomial_tail(n, p, low):
    return sum(comb(n, j)*p**j*(1-p)**(n-j) for j in range(max(0, low), n+1))


def effect_on_word(n, wrong, p, low):
    mark = (1-2*p)/(1-p)
    total = Q(0)
    for active_wrong in range(wrong+1):
        for active_right in range(n-wrong+1):
            k = active_wrong+active_right
            weight = comb(wrong, active_wrong)*comb(n-wrong, active_right)*p**k*(1-p)**(n-k)
            active_effect = 1+(2**k if active_wrong == 0 else 0)
            total += weight*active_effect*binomial_tail(wrong-active_wrong, 2*mark/3, low)
    return total


def verify_selector(n, p, y, low):
    f = (1+y)/2
    s = (1-2*p)*(1-y)/3
    def coeff(d):
        return binomial_tail(d, 1-2*p, low)+int(d >= low)*(1+p)**(n-d)*(1-2*p)**d
    for wrong in range(n+1):
        direct = effect_on_word(n, wrong, p, low)
        expanded = sum(comb(wrong, d)*Q(2,3)**d*Q(1,3)**(wrong-d)*coeff(d) for d in range(wrong+1))
        assert direct == expanded and 0 <= direct <= max(coeff(d) for d in range(n+1))
    def first_moment(v):
        g = 1-p+p*v
        return n*p*v*g**(n-1)*binomial_tail(n-1, s/g, low)
    listed = correct = Q(0)
    for k in range(n+1):
        law = comb(n,k)*p**k*(1-p)**(n-k)
        passes = binomial_tail(n-k, (1-2*p)*(1-y)/(3*(1-p)), low)
        listed += k*law*passes*(1+(1+y)**k)
        correct += k*law*passes*(f+(1+y)**k)
    assert listed == first_moment(1)+first_moment(1+y)
    assert correct == f*first_moment(1)+first_moment(1+y)
    return n+1


def verify_distinguished_test(n, p, y, low):
    """Compare the active-subset marginal with its expansion in local comparison outcomes."""
    probes = n-1
    wrong_reading = (1-y)/3
    recorded = (1-2*p)*wrong_reading/(1-p)
    direct_target = direct_other = Q(0)
    for k in range(probes+1):
        weight = comb(probes,k)*p**k*(1-p)**(probes-k)
        passed = binomial_tail(probes-k, recorded, low)
        direct_other += weight*passed
        direct_target += weight*passed*(1+2*(1+y)**k)
    expanded_target = expanded_other = normalizer = Q(0)
    for d in range(probes+1):
        weight = comb(probes,d)*wrong_reading**d*(1-wrong_reading)**(probes-d)
        a = binomial_tail(d, 1-2*p, low)
        b = (1+p)**(probes-d)*(1-2*p)**d*int(d >= low)
        normalizer = max(normalizer, a+2*b)
        expanded_target += weight*(a+2*b)
        expanded_other += weight*a
    assert direct_target == expanded_target and direct_other == expanded_other
    assert 0 <= direct_other <= direct_target <= normalizer


def marker_check(n, q, z):
    """Classical Bell tests on undisturbed references have the transposed Bell labels."""
    fz = (1+z)/2
    f = (1-q)*fz+q/4
    mark_right = q/(4*f)
    mark_wrong = 3*q/(4*(1-f))
    def selected(labels):
        parity = sum(e % 2 for e in labels) % 2
        return [i for i in range(n) if (labels[i]+labels[(i+1)%n]+i)%3 == parity]
    listed = correct = count = marked_correct = Q(0)
    for labels in product(range(4), repeat=n):
        law = Q(1)
        for e in labels:
            law *= f if e == 0 else (1-f)/3
        positions = selected(labels)
        listed += law*len(positions)
        correct += law*sum(labels[i] == 0 for i in positions)
        for marks in product(range(2), repeat=n):
            joint = Q(1)
            for e,m in zip(labels,marks):
                joint *= q/4 if m else (1-q)*(fz if e == 0 else (1-fz)/3)
            count += joint*sum(marks[i] for i in positions)
            marked_correct += joint*sum(marks[i] for i in positions if labels[i] == 0)
    assert marked_correct == correct*mark_right
    assert count == correct*mark_right+(listed-correct)*mark_wrong


def coherent_marker():
    """Direct four-qubit contraction for arbitrary complex effects on a hidden input."""
    rng = np.random.default_rng(65103)
    bell = np.array([[1,0,0,1],[1,0,0,-1],[0,1,1,0],[0,1,-1,0]])/np.sqrt(2)
    two_local_bells = np.kron(bell[0],bell[0]).reshape(2,2,2,2).transpose(0,3,1,2).reshape(4,4)
    checked = 0
    for _ in range(56):
        x = rng.normal(size=(4,4))+1j*rng.normal(size=(4,4))
        effect = x.conj().T@x
        # Conditioning the two reference registers on a POVM effect on the probes.
        output = np.einsum('ri,ji,sj->rs',two_local_bells,effect,two_local_bells.conj())
        assert np.max(abs(output-effect.T/4)) < 2e-14
        for v in bell:
            assert abs(v@output@v-(v@effect@v)/4) < 1e-14
            checked += 1
    return checked


def uniform_challenges():
    """Pair arbitrary complex joint measurement effects with outcome-dependent guesses and skips."""
    rng = np.random.default_rng(18017)
    bell = np.array([[1,0,0,1],[1,0,0,-1],[0,1,1,0],[0,1,-1,0]])/np.sqrt(2)
    basis = [np.kron(left,right) for left in bell for right in bell]
    phi = [np.outer(state,state) for state in bell]
    identity = np.eye(4)
    measurements = 12
    for _ in range(measurements):
        vectors, _ = np.linalg.qr(rng.normal(size=(16,16))+1j*rng.normal(size=(16,16)))
        expected_correct = reference_correct = expected_count = reference_count = 0.
        for outcome, vector in enumerate(vectors.T):
            effect = np.outer(vector,vector.conj())
            reference = effect.T/16
            # Each register may be skipped. A report can use a different label on each register.
            guesses = [(site, (outcome//(site+1)+site)%4) for site in range(2) if (outcome+site)%3]
            for site,guess in guesses:
                target = np.kron(phi[guess],identity) if site == 0 else np.kron(identity,phi[guess])
                reference_correct += np.trace(target@reference).real
            reference_count += len(guesses)*np.trace(reference).real
            for label,state in enumerate(basis):
                labels = divmod(label,4)
                weight = abs(np.vdot(vector,state))**2/16
                expected_correct += weight*sum(labels[i] == guess for i,guess in guesses)
                expected_count += weight*len(guesses)
        assert abs(expected_count-reference_count) < 5e-14
        assert abs(expected_correct-reference_correct) < 5e-14
    return measurements


def fwht(values):
    """Unnormalized Walsh transform, also valid with Python integers."""
    result = values.copy()
    step = 1
    while step < len(result):
        block = result.reshape(-1, 2*step)
        left = block[:, :step].copy()
        block[:, :step] += block[:, step:]
        block[:, step:] = left-block[:, step:]
        step *= 2
    return result


def graph_neighbors(n, edges):
    result = [set() for _ in range(n)]
    for i,j in edges:
        result[i].add(j)
        result[j].add(i)
    return result


def active_columns(neighbors):
    n = len(neighbors)
    words = np.arange(2**n, dtype=np.uint64)
    columns = []
    for i, adjacent in enumerate(neighbors):
        z = np.zeros_like(words)
        for j in adjacent:
            z ^= (words>>j)&1
        columns.append((((words>>i)&1)|z).astype(bool))
    return columns


def graph_posteriors(neighbors, y):
    """Denominators are omitted in the common integer syndrome masses."""
    n = len(neighbors)
    f = (1+y)/2
    eta = (1+2*y)/3
    columns = active_columns(neighbors)
    wt = np.sum(columns,axis=0,dtype=np.int16)
    powers = np.array([eta.numerator**j*eta.denominator**(n-j) for j in range(n+1)],dtype=object)
    mass = fwht(powers[wt])
    assert min(mass)>0 and sum(mass)==2**n*eta.denominator**n
    nums = []
    for col in columns:
        nums.append(fwht(powers[wt-col])*f.numerator)
    return mass, nums, f.denominator


def graph_direct_check(n, edges, y):
    neighbors = graph_neighbors(n,edges)
    f=(1+y)/2
    denom = [Q(0)]*(2**n)
    nums = [[Q(0)]*(2**n) for _ in range(n)]
    for labels in product(range(4),repeat=n):
        bits = [e&1 for e in labels]
        phases = [e>>1 for e in labels]
        syndrome = sum(((phases[i]+sum(bits[j] for j in neighbors[i]))%2)<<i for i in range(n))
        law = Q(1)
        for e in labels:
            law *= f if e==0 else (1-f)/3
        denom[syndrome] += law
        for i,e in enumerate(labels):
            if e == 0:
                nums[i][syndrome] += law
    mass, numerator, fd = graph_posteriors(neighbors, y)
    total = sum(mass)
    for j in range(2**n):
        assert denom[j] == Q(mass[j],total)
        for i in range(n):
            assert nums[i][j] == Q(numerator[i][j],total*fd)


def graph_table():
    n = 16
    graphs = {"path":[(i,i+1) for i in range(n-1)],
              "star":[(0,i) for i in range(1,n)],
              "square":[(i,i+4) for i in range(12)]+[(i,i+1) for i in range(15) if i%4<3]}
    for name,edges in graphs.items():
        for y in (Q(1,50),Q(1,20)):
            mass, nums, fd=graph_posteriors(graph_neighbors(n,edges),y)
            best=Q(0)
            count=0
            for row in nums:
                # All inclusion tests and output probabilities use integers.
                count+=sum(mass[5*row >= 4*fd*mass])
                j=np.argmax(np.asarray(row/(fd*mass), dtype=float))
                best=max(best,Q(row[j],fd*mass[j]))
            # Check the reported maximum exactly as well.
            assert all(np.all(row*best.denominator <= fd*mass*best.numerator) for row in nums)
            density=Q(count,n*sum(mass))
            if y == Q(1,50): assert density == 0
            print(f"{name:6s} y={float(y):.2f}  maximum={float(best):.7f}  density={float(density):.8f}")
    return 6*n*2**n


def limiting_values():
    a,b = 5/3,8/3
    u=exp(a*b)
    threshold_tail=erfc((a+b)/2)/2
    k=1+exp(-2*b*b)
    selection_density=b*(1+u)*threshold_tail/(a*k)
    precision=(.5+u)/(1+u)
    fidelity=(.5+u)/(2+u)
    hashing=1+fidelity*log2(fidelity)+(1-fidelity)*log2((1-fidelity)/3)
    coefficient=b*(2+u)*threshold_tail*hashing/(4*a*k)
    binary_norm=max(2,1+2*exp(-2*b*b))
    beta=threshold_tail/binary_norm
    alpha=beta*(1+2*u)
    list_errors=.04
    score=selection_density*(precision-.75)-.75*list_errors
    assert .1504 < selection_density < .1505 and .9941 < precision < .9943
    assert .9827 < fidelity < .9829 and .0322 < coefficient < .0323
    assert alpha-3*beta > .09 and (alpha-.02)-3*(beta+.02) > .01
    assert selection_density-list_errors > .11 and .75+score/(selection_density+list_errors) > .785
    print("SEP example: density/y, precision, marker fidelity, qubit coefficient, optical coefficient")
    print(*(f"{x:.10f}" for x in (selection_density,precision,fidelity,coefficient,coefficient/10)))
    print(f"Distinguished test: target={alpha:.9f}, other={beta:.9f}, gap={alpha-3*beta:.9f}")


if __name__ == "__main__":
    cases=0
    for n in (4,6,9,13):
        for p in (Q(1,6),Q(1,4)):
            for y in (Q(1,7),Q(1,23)):
                for low in (1,n//3):
                    cases+=verify_selector(n,p,y,low)
                    verify_distinguished_test(n,p,y,low)
    print(f"{cases} exact Bell-word checks, 32 list moment checks and 32 binary-test marginals")
    for n in (2,3,4):
        marker_check(n,Q(1,7),Q(1,3))
    print(f"Three exact random-marker experiments and {coherent_marker()} Bell probe contractions")
    print(f"{uniform_challenges()} joint two-challenge measurements with position-dependent guesses")
    for n in (3,4,5):
        for y in (Q(0),Q(1,13)):
            graph_direct_check(n,[(i,i+1) for i in range(n-1)],y)
    print("Six exact direct Pauli-word checks of the graph transform")
    print(f"{graph_table()} integer marginal-confidence comparisons")
    limiting_values()

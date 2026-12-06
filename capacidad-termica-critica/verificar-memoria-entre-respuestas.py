"""Check the cloner, the Bell test, and the classical case of the information argument."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import log2


def check_cloner():
    for k in range(1,257):
        weights = [Q(2*(k-r),k*(k+1)) for r in range(k+1)]
        assert sum(weights)==1
        p0 = sum(w * Q(k-r,k) for r,w in enumerate(weights))
        assert p0 == Q(2*k+1,3*k)
        contraction = 2*p0-1
        assert Q(3,2)*contraction-Q(1,2)==Q(1,k)
    print("Clonador: 256 marginales comprobadas con fracciones.")


def entropy(state, keys):
    partial = defaultdict(Q)
    for values, mass in state.items():
        partial[tuple(values[key] for key in keys)] += mass
    return -sum(float(w)*log2(float(w)) for w in partial.values() if w)


def cmi(state, a, b, env):
    return (entropy(state,a+env)+entropy(state,b+env)-
            entropy(state,env)-entropy(state,a+b+env))


def make_example(k, rates):
    state = defaultdict(Q)
    # Independent bits: two at the sender, noise in the old Bob system, noise
    # in the environment, and i.i.d. noise for the new broadcast systems.
    for bits in product(range(2),repeat=k+4):
        p = Q(1,4)
        sender0,sender1,old_noise,env_noise,*fresh = bits
        for bit,rate in zip(bits[2:],rates):
            p *= rate if bit else 1-rate
        before = (sender0,sender1)
        after = sender0 ^ sender1
        bob = sender0 ^ old_noise
        env = sender1 ^ env_noise
        public = sender0
        new = [sender1^noise for noise in fresh]
        state[(*before,after,bob,env,public,*new)] += p
    assert sum(state.values())==1
    return state


def check_information():
    for k,noisy in product(range(1,7),(False,True)):
        rates = (Q(1,8),Q(1,4),*[Q(1,3) if noisy else Q(0)]*k)
        law = make_example(k,rates)
        before, after, old = (0,1),(2,),(3,)
        env, public = (4,),(5,)
        origins = cmi(law,before,old,env)
        entropy_after = entropy(law,after+public)-entropy(law,public)
        eps = 1e-12
        new_terms, bounds = [], []
        for i in range(k):
            earlier = tuple(range(6,6+i))
            fresh = (6+i,)
            old_term = cmi(law,after,old,env+public+earlier)
            grouped = cmi(law,after+earlier+public,old,env)
            assert old_term <= grouped+eps and grouped <= origins+eps
            new_terms.append(cmi(law,after,fresh,env+public+old+earlier))
            bounds.append(cmi(law,after,old+fresh,env+public+earlier))
            assert abs(bounds[-1]-old_term-new_terms[-1])<eps
        assert abs(sum(new_terms)-cmi(law,after,tuple(range(6,6+k)),env+public+old))<eps
        assert sum(new_terms)<=2*entropy_after+eps
        assert min(bounds)<=origins+2*entropy_after/k+eps
    print("Reglas de la cadena: 12 fuentes clásicas con registro previo y respuestas nuevas.")


def check_bell_test():
    for ideal in (Q(1,2),Q(3,5),Q(7,8),Q(1)):
        effect = (1+2*ideal)/3
        assert 2*(effect-Q(2,3))==Q(2,3)*(2*ideal-1)
    print("Test Pauli: diferencia normalizada exacta del contraste de Bell.")


if __name__ == "__main__":
    check_cloner()
    check_information()
    check_bell_test()

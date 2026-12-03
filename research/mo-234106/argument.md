# A common zero forces growth after deleting the small Euler factors

Fix a nonprincipal primitive real Dirichlet character χ. Write S_N for any finite set of primes containing all primes at most N. The extra primes can be chosen independently for each N. Put a_N(n) = χ(n) if no prime in S_N divides n and a_N(n) = 0 otherwise. Let B_N(x) = ∑_{1≤n<x} a_N(n)n^{-ε}.

Let ρ be a nontrivial zero of L(s,χ) and write σ = Re ρ. Choose 0 < ε < σ/2 and put w = ρ−ε. For fixed N the sequence a_N is a nonprincipal Dirichlet character at the raised level q∏_{p∈S_N}p. Indeed it is the character induced from χ there. Reduction of units to the original level is surjective, so it still has zero sum over a period. Its Dirichlet series F_N(s) converges for Re(s)>0 by summation by parts. On Re(s)>1 the Euler product gives F_N(s) = L(s,χ)∏_{p∈S_N}(1−χ(p)p^{-s}), and analytic continuation gives the identity on Re(s)>0. In particular F_N(ρ)=0 for every choice of S_N.

Partial summation gives F_N(ρ) = w∫₁^∞ B_N(t)t^{-w−1}dt. The strict endpoint convention affects only integer t, a set of measure zero. For 1<t≤N all terms with n>1 vanish, so B_N(t)=1. Since w∫₁^∞t^{-w−1}dt=1, subtraction yields

    −1 = w∫_N^∞ (B_N(t)−1)t^{-w−1}dt.

For N≥2, set K_N = sup_{x≥1} |B_N(x)|/x^ε, which is finite since the periodic coefficients have mean zero. The integral estimate gives

    1 ≤ |w|(K_N+1) N^{2ε−σ}/(σ−2ε).

Thus K_N ≥ (σ−2ε)N^{σ−2ε}/|ρ−ε| − 1. The divergence is independent of every choice of extra primes, including choices made to force |F_N(ε)|<M.

The classical zero-counting theorem supplies a zero with 0<σ<1 for the nonprincipal character modulo 4. The functional equation pairs σ with 1−σ, so a zero with σ≥1/2 exists. Taking ε=1/8 and M=|L(1/8,χ)|+1 disproves the universally quantified registered statement. The argument applies whether or not GRH holds.

Bennett, Martin, O’Bryant and Rechnitzer, *Counting zeros of Dirichlet L-functions*, Theorem 1.1, Math. Comp. 90 (2021), 1455–1482. https://doi.org/10.1090/mcom/3599

Lean status: the companion code verifies the exact cutoff lemma, measurability, dominated convergence to one on Re(s)>2ε and the resulting obstruction at a common zero of the Abel transforms. The identification with the induced L-function and the existence of a nontrivial zero in this argument use classical results outside that certificate.

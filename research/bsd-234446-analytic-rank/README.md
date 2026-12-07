# Central derivatives for 234446.a1

For the curve \(y^2+xy=x^3-x^2-79x+289\), Lean proves that the algebraic rank is 4. Assume the real Fricke identity for the Fourier series formed from its Hasse–Weil coefficients. Under this assumption, weak BSD is equivalent to the vanishing of both the central value and the second logarithmic Mellin moment. If the central value vanishes, weak BSD is equivalent to the ordinary second derivative vanishing at 1.

The proof compares all meromorphic continuations by uniqueness. At a central zero their order is positive. The explicit rank calculation and strict positivity of the fourth derivative of the completed function give the criterion. Proving the Fricke identity and proving the required central equalities are separate mathematical tasks.

The Fourier coefficients, local Euler factors and interval certificates are included under `dependencies`. The second logarithmic moment uses the actual coefficients of the curve. The arithmetic calculation is in the adjacent directory [bsd-234446-two-descent](../bsd-234446-two-descent). The degree-four moment bound and the Mellin normalization use the archived work in [PR 140030](https://github.com/lefttosolve2/open-math-agents/pull/140030) and [PR 121256](https://github.com/lefttosolve2/open-math-agents/pull/121256). The absolute-convergence proof credits @yhay81 and @alex036 in its source.

## A certified enclosure at the central point

Under the same Fricke identity, Lean proves that the ordinary central value has absolute value strictly less than 1/200. Folding the Mellin integral at 1 expresses it as twice the sum of aₙ qⁿ/n for q = exp(−2π/√234446). The first 900 coefficients come from the verified Euler product. Directed integer rounding bounds the finite sum and the coefficient estimate |aₙ| ≤ n controls the infinite tail.

Consequently, if twice the winding value is an integer multiple of a real period at least 1/100, the central value is exactly zero. With that period relation the rank-four test reduces to L″(1) = 0. The relation between the modular parametrization and that period is an explicit hypothesis. The result is in [WeakBSDWinding234446.lean](WeakBSDWinding234446.lean), with the analytic identity in [CentralWindingMellin234446.lean](CentralWindingMellin234446.lean).

## The real period for this model

Completing the square gives (2y+x)² = 4x³ − 3x² − 316x + 1156. Lean isolates the three roots ℓ, m, u in [−41/4, −10], [5, 21/4] and [22/4, 23/4], respectively, and proves the factorization. It then proves π/AGM(√(u−ℓ), √(u−m)) > 1. This is the AGM expression for the period of the identity component. The curve has two real components. See [Cremona, Algorithms for Modular Elliptic Curves, §3.7](https://wstein.org/edu/Fall2003/252/references/cremona-algs/Cremona-Algorithms_for_modular_elliptic_curves.pdf).

Using this explicit expression removes the period-size assumption from the criterion. The cusp calculation below gives geometric hypotheses for the winding value to belong to this lattice. The Fricke identity remains an input. See [the period bound](RealPeriodAGM234446.lean) and [its application to weak BSD](WeakBSDPeriod234446.lean).

## The cusp divisor and the central value

At level 234446, the Hecke operators at 3 and 5 multiply the cusp difference by 4 and 6. The elliptic quotient has Frobenius traces −3 and −4 at these primes. Its image of the cusp difference is therefore killed by both 7 and 10, hence vanishes. Lean checks six determinant-one representatives, both finite-field point counts, and the group argument. Given Hecke equivariance, real modular uniformization and its integral-path identification, this proves the period relation used above and the vanishing of the central value. The Fricke identity remains an input to the formal criterion for the second derivative. [Lean calculation](CuspidalWinding234446.lean)

The cusp classes are orbits of the rational projective line under the determinant-one matrices that define Γ₀(234446). On this quotient Lean evaluates every term in the good-prime Hecke sums at 0 and ∞. It derives the factors 4 and 6 for any abelian-group-valued map on the cusps. Consequently the central-value proof needs only the projected eigenvalue identities at 3 and 5 on the Hecke side. The modular parametrization and real period comparison remain geometric inputs. [Full Hecke orbit and central-value theorem](CuspidalHeckeOrbit234446.lean)

At the bad primes, explicit rational points on the model give a smooth point and a singular residue class at 2. At 117223, the file verifies the split node, a multiplicative-order certificate of size 117222 and a rational point with formal parameter of valuation one. [Local arithmetic certificates](BadPrimeDensity.lean)

## Reproduction

Use the Left to Solve formal-conjectures environment with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. From the formal-conjectures checkout, run the command below. The last argument is a local checkout containing [Michael Stoll’s Mordell–Weil proof](https://github.com/MichaelStollBayreuth/EllipticCurves/tree/c4c72f486112ab61eca3b1a69135ec06789897f8).

```sh
lake env sh /path/to/research/bsd-234446-analytic-rank/check.sh /path/to/EllipticCurves
```

The script compiles the two-descent, the pinned Mordell–Weil source and the analytic calculation in a temporary directory. It renames Stoll’s naive-height identifier to avoid a name collision with the regulator library. The final theorems print the axioms `propext`, `Classical.choice` and `Quot.sound`.

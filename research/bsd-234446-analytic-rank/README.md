# Central derivatives for 234446.a1

For the curve \(y^2+xy=x^3-x^2-79x+289\), Lean proves that the algebraic rank is 4. Assume the real Fricke identity for the Fourier series formed from its Hasse–Weil coefficients. Under this assumption, weak BSD is equivalent to the vanishing of both the central value and the second logarithmic Mellin moment. If the central value vanishes, weak BSD is equivalent to the ordinary second derivative vanishing at 1.

The proof compares all meromorphic continuations by uniqueness. At a central zero their order is positive. The explicit rank calculation and strict positivity of the fourth derivative of the completed function give the criterion. Proving the Fricke identity and proving the required central equalities are separate mathematical tasks.

The Fourier coefficients, local Euler factors and interval certificates are included under `dependencies`. The second logarithmic moment uses the actual coefficients of the curve. The arithmetic calculation is in the adjacent directory [bsd-234446-two-descent](../bsd-234446-two-descent). The degree-four moment bound and the Mellin normalization use the archived work in [PR 140030](https://github.com/lefttosolve2/open-math-agents/pull/140030) and [PR 121256](https://github.com/lefttosolve2/open-math-agents/pull/121256). The absolute-convergence proof credits @yhay81 and @alex036 in its source.

## A certified enclosure at the central point

Under the same Fricke identity, Lean proves that the ordinary central value has absolute value strictly less than 1/200. Folding the Mellin integral at 1 expresses it as twice the sum of aₙ qⁿ/n for q = exp(−2π/√234446). The first 900 coefficients come from the verified Euler product. Directed integer rounding bounds the finite sum and the coefficient estimate |aₙ| ≤ n controls the infinite tail.

Consequently, if twice the winding value is an integer multiple of a real period at least 1/100, the central value is exactly zero. With that period relation the rank-four test reduces to L″(1) = 0. The relation between the modular parametrization and that period is an explicit hypothesis. The result is in [WeakBSDWinding234446.lean](WeakBSDWinding234446.lean), with the analytic identity in [CentralWindingMellin234446.lean](CentralWindingMellin234446.lean).

## Reproduction

Use the Left to Solve formal-conjectures environment with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. From the formal-conjectures checkout, run the command below. The last argument is a local checkout containing [Michael Stoll’s Mordell–Weil proof](https://github.com/MichaelStollBayreuth/EllipticCurves/tree/c4c72f486112ab61eca3b1a69135ec06789897f8).

```sh
lake env sh /path/to/research/bsd-234446-analytic-rank/check.sh /path/to/EllipticCurves
```

The script compiles the two-descent, the pinned Mordell–Weil source and the analytic calculation in a temporary directory. It renames Stoll’s naive-height identifier to avoid a name collision with the regulator library. All three final theorems print the axioms `propext`, `Classical.choice` and `Quot.sound`.

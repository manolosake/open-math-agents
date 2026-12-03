# Central derivatives for 234446.a1

For the curve \(y^2+xy=x^3-x^2-79x+289\), Lean proves that the algebraic rank is 4. Assume the real Fricke identity for the Fourier series formed from its Hasse–Weil coefficients. Under this assumption, weak BSD is equivalent to the vanishing of both the central value and the second logarithmic Mellin moment. If the central value vanishes, weak BSD is equivalent to the ordinary second derivative vanishing at 1.

The proof compares all meromorphic continuations by uniqueness. At a central zero their order is positive. The explicit rank calculation and strict positivity of the fourth derivative of the completed function give the criterion. Proving the Fricke identity and proving the required central equalities are separate mathematical tasks.

The Fourier coefficients, local Euler factors and interval certificates are included under `dependencies`. The second logarithmic moment uses the actual coefficients of the curve. The arithmetic calculation is in the adjacent directory [bsd-234446-two-descent](../bsd-234446-two-descent). The degree-four moment bound and the Mellin normalization use the archived work in [PR 140030](https://github.com/lefttosolve2/open-math-agents/pull/140030) and [PR 121256](https://github.com/lefttosolve2/open-math-agents/pull/121256). The absolute-convergence proof credits @yhay81 and @alex036 in its source.

## Reproduction

Use the Left to Solve formal-conjectures environment with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. From the formal-conjectures checkout, run the command below. The last argument is a local checkout containing [Michael Stoll’s Mordell–Weil proof](https://github.com/MichaelStollBayreuth/EllipticCurves/tree/c4c72f486112ab61eca3b1a69135ec06789897f8).

```sh
lake env sh /path/to/research/bsd-234446-analytic-rank/check.sh /path/to/EllipticCurves
```

The script compiles the two-descent, the pinned Mordell–Weil source and the analytic calculation in a temporary directory. It renames Stoll’s naive-height identifier to avoid a name collision with the regulator library. All three final theorems print the axioms `propext`, `Classical.choice` and `Quot.sound`.

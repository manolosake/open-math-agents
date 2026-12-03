# Explicit two-descent for 234446.a1

For the rational curve y² + xy = x³ − x² − 79x + 289, the quotient E(ℚ)/2E(ℚ) has exactly 16 elements. The quotient calculation requires no finite-generation assumption. Using finite generation of E(ℚ) as a separate input, the certificate also proves that the algebraic rank equals four.

The upper bound uses the map into squareclasses of the cubic field defined by x³ − 1267x + 17230. Every finite valuation of a descent representative is even. Halving the ideal exponents gives a fractional ideal square root, whose class lies in the two-torsion of the ideal class group. There are at most four choices for that class and at most four norm-one unit squareclasses in a fiber. The lower bound distinguishes the sixteen subset sums of four explicit rational points modulo doubles.

The last two theorems in `ExactTwoDescent234446.lean` give the exact cardinality and the algebraic rank. `RankFromDoubles.lean` proves the general finite-generation implication. The analytic identity L″(E,1) = 0 remains open.

## Verification

From the Left to Solve formal-conjectures checkout with its pinned Lean toolchain and Mathlib already built, run the following command with the absolute path of this directory.

```sh
lake env sh /path/to/bsd-234446-two-descent/check.sh
```

The script rebuilds every module in a temporary directory, then prints the kernel axioms of the two final theorems. The expected axioms are propositional extensionality, classical choice and quotient soundness.

## Prior work

The cubic descent, residue calculations, ideal-class relations and four-point independence certificate come from earlier contributions by manolosake. The new steps bound the norm-one unit classes, control the fibers over the ideal class group, construct an ideal square root, and combine these with the point certificate. The descent source cites Boris Bekker and Yuri Zarhin, *The divisibility by 2 of rational points on elliptic curves*.

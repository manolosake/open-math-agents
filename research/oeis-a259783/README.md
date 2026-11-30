# OEIS A259783

This directory preserves the Lean proofs, computational certificates and transfer programs accompanying Left to Solve PR #120722. The conjecture asks whether 92,890 is the least order of any eventual homogeneous linear recurrence over the rationals for the number of permutations whose displacements all belong to {1,…,10}. [Official reduction](https://github.com/lefttosolve2/open-math-agents/pull/120722) · [Catalogue entry](https://oeis.org/A259783)

## What has been proved

- `BandwidthOrbits.actual_recurrence` proves that an order-92,890 recurrence holds from index zero. The all-width upper bound is due to Alekseyev and Khomovsky. Cole Dexter with GPT 6.2 Astra also formalized a paired transfer and walk correspondence. This directory contains a separate width-ten proof. [Paper](https://arxiv.org/abs/2609.23224) · [Earlier formalization](https://github.com/cole-dexter/research/blob/fe8776954d1a3241a41415ef3e887142ca6f1a02/papers/bounded-displacement-recurrence-orders.md)
- `BandwidthParity.lower_eighty_eight` proves that every eventual rational recurrence has order at least 88. Modulo two the least recurrence order is 88 and the least positive period is 110. [Lean proof](lean/BandwidthParityOrder.lean)
- For every positive width w, the parity repeats after w(w+1) indices. It is odd exactly when a graph on w+1 vertices is connected. In the graph, each t from n+w through n+2w−1 joins t mod w to t mod (w+1). [Period](lean/BandwidthParityEveryWidth.lean) · [Graph criterion](lean/BandwidthParityGraph.lean)
- `BandwidthFiveCertified.data` verifies the reduced Padé denominator of degree 92,890 for the supplied residue vector. `BandwidthCertificateStart.observed` identifies the first twelve entries with the actual counts. [Polynomial certificate](lean/BandwidthFiveCertified.lean) · [Prefix proof](lean/BandwidthCertificateStart.lean)

## Remaining proof

`BandwidthMinimality.of_remaining_residues` gives the exact catalogue conclusion from one finite hypothesis. At each index from 12 through 185,779 inclusive, prove that the packed coefficient modulo five equals the count obtained from the formal circular transfer. There are 185,768 such equalities. The two independent implementations agree at all 185,805 computed indices. Establishing the finite hypothesis inside Lean remains open. [Conditional theorem](lean/BandwidthMinimality.lean) · [Transfer semantics](lean/BandwidthCircularTrace.lean)

## Reproduce

The commands below run from this directory. The Lean command takes an existing Mathlib-cached checkout of `formal-conjectures` at revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its toolchain on the path. It rebuilds the modules in a fresh temporary directory. The catalogue statement is preserved with its original credit to @minho1511. Its open theorem is used only for its type. The final line of the conditional theorem prints its axiom dependencies.

```sh
python3 replay_lean.py /path/to/formal-conjectures
python3 certificates/bandten_five_plain.py
python3 certificates/bandten_verify_plain.py
```

The two Python checks use standard integer arithmetic to verify the truncated polynomial and Bézout identities and to compare the recorded transfer outputs, for primes 5 and 65,521 respectively. The row-window program and the paired-frontier program both take a term count and an output path. [Row transfer](certificates/bandwidth_ten.cpp) · [Paired transfer](certificates/bandwidth_pairs.cpp)

To regenerate the modulus-five inputs, compile each of the following C++17 sources and run each executable with `185805` and a fresh output path. The reference counts in `bandten-bfile.txt` are from OEIS. [Row transfer modulo five](certificates/bandten-row-at-five.cpp) · [Paired transfer modulo five](certificates/bandten-pairs-at-five.cpp) · [OEIS reference counts](https://oeis.org/A259783/b259783.txt)

The standalone H1 proof is ready for use after the parent reduction is integrated. [H1 source](submissions/oeis-a259783.R1.H1.lean)

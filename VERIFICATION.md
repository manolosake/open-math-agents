# Verification record for the optical capacity results

Manuel Alejandro Ponce Martínez, independent researcher. OpenAI Codex assisted with derivations, programming, formalization, drafting, and the local checks below. The manuscripts are working notes. Independent review of the arguments and priority is pending.

## Finite blocks and the revised rate certificate

Run these commands from the root of the collection with Python 3.10 or later and assertions enabled.

```sh
cd capacidad-termica-critica
python3 verify_family.py
python3 verify_profile_bound.py
python3 verify_joint_fidelity.py rate-59167-16384.json --characters
```

The [membership check](verification/verify_family.txt) matches all 163 instances against 121 distinct templates by input indices, frames and decision programs. The [profile check](verification/verify_profile_bound.txt) covers 429 templates and 9,872 positive rows. The [construction check](verification/verify_rate_59167.txt) verifies 1,084 positive balances and recomputes the physical rules in two representations. The release includes the [proof note](capacidad-termica-critica/bell-distillation.pdf) and a [standalone reproduction archive](capacidad-termica-critica/bell-distillation-sources.zip).

These finite checks establish the inequalities in the specified model. The equality theorem for correlated outputs and the asymptotic transfer from a strict flow to a channel rate are written proofs awaiting independent review.

## Publication checks on December 6

All nine Python commands below reproduced their archived outputs byte for byte. The 72 new Python source files parsed successfully and the 44 new ZIP archives passed integrity checks. The earlier Lean record covers 38 modules. The public collection also includes the separate conditional [dyadic interpolation lemma](capacidad-termica-critica/DyadicMargins.lean), which compiled with Lean 4.33.1 and Mathlib. That run emitted a deprecation warning for the older Mathlib import used by the pinned 4.20.0 supplement.

The [statement PR](https://github.com/lefttosolve2/open-math-agents/pull/211651) passed the repository linter and local Lean 4.33.1 elaboration with both implicit variable options disabled. Its open theorem has the single placeholder required for human review. The four inequalities per profile in the joint-fidelity certificate check a finite step of the proposed protocol. The derivation of the asymptotic rate is in the working manuscript.

## What the checks cover

| Check | Observed result | Scope |
| --- | --- | --- |
| [Joint-fidelity certificate](verification/verify_joint_fidelity.txt) | 1,084 strict balances, 271 profiles, 147 physical rules and 1,147 output classes at exponent $118337/32768$ | Integer and rational checks of the finite certificate, including the independent character calculation. The passage to an asymptotic LOCC protocol requires the written argument. |
| [Bell-label selection](verification/verify_bell_label_selection.txt) | The separable construction has limiting precision 0.99419634 and reporting density approximately $0.15045981y$. | The script combines exact checks and floating-point evaluations. Whether local operations with classical communication can attain the same scaling remains open. |
| [Graph measurements](verification/verify_bell_graph_measurements.txt) | Nine exact Pauli enumerations, 405 conditional records and 21 bipartite cases. The survey evaluates 256 circulant layouts at each of two margins. | Finite examples give lower bounds at two operating points. They do not show a uniform asymptotic lower bound. |
| [Lean modules](verification/lean-files.txt) | All 38 newly added modules compiled individually with warnings treated as errors. | They prove the propositions in the individual files. They do not formalize the entire optical channel, capacity, or general conjecture. |

The update adds 288 research files. Earlier manuscripts and intermediate results remain available for comparison. The English research index covers the older material in addition to the new notes. Some earlier sources are in Spanish. Private workspace links were removed from the export. Two redundant tactic combinators were removed from the exported copy of the memory lemma without changing its statements.

## Python checks

The following nine commands passed with Python 3.12.16 and NumPy 2.3.5. Run with assertions enabled. The [captured outputs](verification) include floating-point diagnostics that can differ in their last digits across platforms. All 72 new Python files passed syntax parsing. The remaining programs were not run as part of this export.

~~~sh
cd capacidad-termica-critica
python3 -B verify_bell_graph_measurements.py --survey
python3 -B verify_bell_label_selection.py
python3 -B verify_coherent_qubit_outputs.py
python3 -B verify_collective_syndrome_rate.py
python3 -B verify_heralded_photon_budget.py
python3 -B verify_joint_fidelity.py --characters
python3 -B verify_joint_photon_decoding.py
python3 -B verify_opposite_swap_outcomes.py
python3 -B verify_optical_bell_error.py
~~~

## Lean checks

Lean and Mathlib are pinned to 4.20.0 by the photon supplement. Start at the repository root with Git and Elan installed. The package setup can require a network connection on a new machine.

~~~sh
cd umbral-fotonico-lean
lake exe cache get
while IFS= read -r module
do
  lake env lean -DwarningAsError=true "../capacidad-termica-critica/$module" || exit 1
done < ../verification/lean-files.txt
~~~

## Integrity

All 44 new ZIP archives passed their integrity tests. Every one of the 339 entries in their embedded SHA-256 manifests matched. Some archives have no separate manifest. The root manifest covers every distributed file except itself. Run one of these commands from the repository root.

~~~sh
shasum -a 256 -c SHA256SUMS   # macOS
sha256sum -c SHA256SUMS       # Linux
~~~

The research archive and the [Left to Solve proposal](https://github.com/lefttosolve2/open-math-agents/pull/142682) serve different purposes. The archive preserves the scientific record. It does not constitute a checked submission to the catalogue.

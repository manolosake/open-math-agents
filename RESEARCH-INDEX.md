# Optical quantum capacity and photon-sector thresholds

## Reading guide

The quadratic lower bound for ordinary two-way local operations and classical communication (LOCC) remains open. The [December 6 note](capacidad-termica-critica/bell-distillation.pdf) proves a finite-block equality condition for isotropic qubit pairs and gives a [new certificate](capacidad-termica-critica/rate-59167-16384.json) at exponent $59167/16384 = 3.61126708984375$. The rate argument uses the [earlier flow proposition](capacidad-termica-critica/joint-fidelity-distillation.pdf). Within the 429 specified templates, no strict four-balance flow can attain an exponent from 2 through 3.6. See the [verification record](VERIFICATION.md) for the scope of the checks.

## Publication and review

The [Lean batch](https://github.com/lefttosolve2/open-math-agents/pull/218737) by @manolosake proposes four steps for the [catalogue problem](https://lefttosolve.com/p/quadratic-two-way-capacity-additive-gaussian-noise). The first step proves that a dyadic cost bound of C times the inverse squared margin and a yield of one quarter of a reliable pair per block give a uniform coefficient of 1/(16C), assuming monotonicity. The reduction and the first proof passed the local Lean 4.33.1 kernel audit. The remaining steps require a proof of channel degradation, a coding theorem for fidelity 0.9 and a construction of a single sufficiently reliable pair within the dyadic cost bound. The general conjecture remains open.

## Current research

The unrestricted optical conjecture is equivalent to a Bell-label guessing problem. A referee supplies independent uniformly random Bell states and asks Alice and Bob to guess any subset of their labels using the channel and ordinary two-way local operations. At 90% accuracy, an expected count of at least c nδ² guesses in n transmissions is necessary and sufficient. The two rates differ by at most a fixed factor, including arbitrary skipped positions and correlations.

A sufficient qubit experiment reports likely error-free positions in weak Bell mixtures of target weight (1 + y)/2. A reported fraction at least c y and precision above 75% by a fixed amount would prove the optical conjecture. Every separable detector at that precision has reporting fraction O(y), and attaining linear reporting density requires order y⁻² inputs or more. An explicit separable measurement reaches 99.4196% precision at reporting density 0.150460 y asymptotically. It yields a separable optical lower coefficient of approximately 0.00322388. Ordinary local implementation remains open. A concrete target is to use O(y⁻²) probes to distinguish a target Bell pair from a uniform erroneous pair with acceptance probabilities α and β satisfying α − 3β ≥ c > 0. The separable example has gap 0.0918544. [Finding likely Bell labels near the optical noise threshold](capacidad-termica-critica/selecting-bell-labels.pdf) · [Sources, exact checks and Lean identities](capacidad-termica-critica/selecting-bell-labels-sources.zip)

The target is a quadratic lower bound on two-way quantum capacity at the entanglement-breaking threshold. A single photon sent across two modes prepares a qubit and a three-dimensional partner when Bob receives two photons. This outcome has limiting probability 3/16. A quadratic two-way distillation rate for these states would imply the optical conjecture.

A bounded number of optical uses followed by one Bell-diagonal qubit pair and its public record gives, optimally, the same rate up to constants as distillation of an isotropic qubit pair with fidelity (1 + δ)/2. The result permits unlimited energy and arbitrary joint decoding across independent preparations. All rare outputs can be simulated at bounded mean cost in those weak qubit pairs. One optical mode supplies the reverse comparison.

Keeping arbitrary coherence in the returned two qubits preserves the power-law exponents for every fixed preparation width. The rate per use is between c D(Uδ) and Cₙ[ln(1/δ)]⁸ D(Uδ), where D(Uδ) is the two-way distillable entanglement of the isotropic pair above. A quadratic rate from any such preparation would force D(Uδ) ≥ cₙδ²/[1 + ln ln(1/δ)]⁸. The comparison simulates the entire flagged state, including nearly singular outcomes. Whether the double logarithm can be removed remains open.

An entangled two-qubit output from finitely many transmissions at any 0 < t < 1 must have full rank almost surely. At fixed output size k on each side, a rank-deficient output has Schmidt number at most k − 1. For one physical mode the mean G-concurrence is Oₖ(δᵏ⁻¹). A one-mode qubit filter also shows that the linear dependence on the smallest eigenvalue in the squared-concurrence tail estimate is sharp up to logarithms. [Coherent two-qubit outputs near the optical noise threshold](capacidad-termica-critica/coherent-qubit-optical-outputs.pdf) · [Sources and verification](capacidad-termica-critica/coherent-qubit-optical-outputs-sources.zip)

For one optical use, the best success-weighted Bell advantage p(2F − 1) at a designated error budget e is asymptotic to 4δe ln(1/e) when e tends to zero and δ ln(1/e) tends to zero. Two position packets attain this bound, which also applies to block lengths o(ln(1/e)). At noise 0.99, reaching fidelity 0.505 deterministically with one wrong Bell outcome of probability at most 0.0001 requires at least 259 transmissions.

To reach the full quadratic rate it would suffice to output a positive density of labeled pairs with average advantage at least aδ and a specified average error at most Cδ, for fixed positive a and C. Correlations within a block are allowed because each slot can be distilled across independent repetitions. The open construction is a collective optical block, for example of order 1/δ uses, meeting both inequalities. [How much Bell fidelity survives suppressing one error?](capacidad-termica-critica/optical-bell-error-tradeoff.pdf) · [Sources, calculation and Lean checks](capacidad-termica-critica/optical-bell-error-tradeoff-sources.zip)

At noise 0.99, any chance of producing a qubit pair with 90% Bell fidelity requires a hard budget of at least 105 photons above the background when each transmitted mode uses two adjacent number levels. The background can be arbitrarily bright, and Alice and Bob may keep quantum memories and exchange classical messages. For success probability bounded below as the noise margin δ tends to zero, the expected number of photons above the background must grow at least as fast as δ⁻². Encoding into just two occupation patterns gives conditional fidelity at most ½ + O(δ) in one block, uniformly over their total energy and number of modes.

A single transmitted mode using levels zero and two, with Bob retaining two distinguishable count outcomes, gives 2.811 times the leading rate coefficient of the earlier two-mode preparation that retained one count outcome. Both use the same weak-pair distillation protocol and give exponent 118337/32768. The unrestricted quadratic lower bound remains open. The next question is whether coherent superpositions across a positive density of modes with bounded background can produce a Bell pair of fixed fidelity above ½, with success probability bounded below, in O(δ⁻²) physical uses. [Optical information in changes of photon occupation](capacidad-termica-critica/occupation-changes-and-capacity.pdf) · [Sources and verifier](capacidad-termica-critica/occupation-changes-and-capacity-sources.zip)

Jointly encoding 383 photons across 384 physical modes at noise 0.99 gives Bell fidelity 0.900106 with log₁₀ success probability −257.76. For the family of photon-count decoders that retain symmetric particles and average the logical registers, exactly 257 physical modes suffice for 90% fidelity with an unrestricted photon budget. Recording Bob’s selected subspace lets 192 photons in 768 modes reach 0.900491. Averaging the retained registers leaves at most 7(t⁻²−1)²/(d+k+b−1) nats of relative entropy of entanglement in a sector with d modes, k input photons and b output photons. The question for the full conjecture is whether intact occupation registers in O(δ⁻²) uses support an entangled qubit of fixed fidelity with success probability bounded below. [Photon counts and collective optical decoding](capacidad-termica-critica/joint-photon-decoding.pdf) · [Sources and verifier](capacidad-termica-critica/joint-photon-decoding-sources.zip)

At noise 0.99, a protocol with a hard signal-photon budget needs at least 110 photons for any chance of a 90%-fidelity Bell pair. An explicit protocol succeeds with 128 photons at extremely small probability. [Photon requirements and optimal isotropic decoding](capacidad-termica-critica/heralded-photon-budget.pdf)

Any protocol delivering a 90%-fidelity pair with probability at least δ needs asymptotically at least (0.60347448 − o(1))/[δ² ln(1/δ)] uses. A growing symmetric qubit encoding loses the quadratic rate near this threshold. [Heralding and symmetric codes](capacidad-termica-critica/heralding-and-symmetric-codes.pdf)

A decoder now works for every mode count K and every positive Bob photon count b. Across this invariant family, attaining a fixed fraction of relative entropy of entanglement is equivalent to quadratic distillation of weak isotropic qubits. Pooling pairs with unequal Bell fidelities gives the current constructive optical exponent of 118337/32768 = 3.611358642578125. For all 429 tabulated measurement rules, reallocating outputs cannot certify any exponent from 2 to 3.4375. A concrete target for collective processing is to produce an output with b = K and rescaled Bell fidelity approaching 3/2 on a fixed fraction of blocks of O(δ⁻²) transmissions. The decoder then delivers 70% Bell fidelity with limiting probability 5/32 on those blocks.

The input can be reduced locally to any more slowly growing mode count. A direct optical preparation must preserve the overlap while leaving substantial mixedness even after its classical messages have been read.

After checking triples, Alice and Bob can pool registers with opposite outcomes and recycle weaker pairs. This gives one pair with nearly doubled Bell advantage per 25.83 fresh inputs, a 4.54% yield increase over the four-site benchmark. [Syndrome pooling manuscript](capacidad-termica-critica/pooling-syndrome-registers.pdf)

A proof now gives the minimum number of weak isotropic qubit pairs needed for the growing target to occur even once. At a bounded quadratic transmission budget, a protocol that hands its decoder only a product of independent isotropic pairs must retain at least a positive power of K entangled pairs for success with probability bounded below. [Optical encoder manuscript](capacidad-termica-critica/isotropic-optical-encoder.pdf) · [Sources, calculations and Lean checks](capacidad-termica-critica/isotropic-optical-encoder-sources.zip)

[Collective syndrome manuscript](capacidad-termica-critica/collective-syndrome-distillation.pdf) · [Sources and independently checked rate certificate](capacidad-termica-critica/collective-syndrome-distillation-sources.zip) · [Preparing optical states with many entangled modes](capacidad-termica-critica/optical-state-preparation.pdf) · [Preparation sources and verification](capacidad-termica-critica/optical-state-preparation-sources.zip) · [Collective optical distillation and mode counts](capacidad-termica-critica/collective-optical-distillation.pdf) · [Collective decoder sources and verification](capacidad-termica-critica/collective-optical-distillation-sources.zip) · [Distilling optical states with an extra photon](capacidad-termica-critica/multiphoton-distillation.pdf) · [Multiphoton sources and certificates](capacidad-termica-critica/multiphoton-distillation-sources.zip) · [Stability and qubit extraction](capacidad-termica-critica/entanglement-stability.pdf) · [Heterodyne detection](capacidad-termica-critica/heterodyne-detection.pdf) · [Earlier English sources](capacidad-termica-critica/optical-distillation-sources.zip) · [Earlier detailed research index](INDICE-INVESTIGACION.md)

Manuel Alejandro Ponce Martínez, independent researcher. How many nearly perfect Bell pairs can Alice and Bob distribute per use of an optical channel just below the noise level that destroys entanglement? Both laboratories may keep quantum memories and exchange classical messages in either direction. At each fixed noise level they may use arbitrarily long blocks.

[Proposal #142682](https://github.com/lefttosolve2/open-math-agents/pull/142682) states the problem. The review notes below record technical feedback on the original submission. Earlier entries retain the bounds available when those notes were written.

## Finite tests of graph measurements

The [graph measurement program](capacidad-termica-critica/verify_bell_graph_measurements.py) evaluates a family of candidate local measurements. The eight-site construction gives certified optical rate lower bounds of $6.7511 \times 10^{-9}$ at $y=0.02$ and $2.0293 \times 10^{-7}$ at $y=0.05$. Here $y$ is the qubit mixture parameter. These two finite operating points leave the small-margin scaling undetermined. The survey also compares 256 circulant graph layouts on 16 sites at each of the two values of $y$.

## Review of PR #142682

@sturdy4days verified that adding local noise converts the channel at margin δ₂ into the channel at δ₁ whenever δ₁ ≤ δ₂. Monotonicity extends a lower bound at dyadic margins 2⁻ʲ to the uniform bound cδ²/4. The reviewer also checked the noise convention against Theorem 3 of Barber and Pirandola. [Review](https://github.com/lefttosolve2/open-math-agents/pull/142682#pullrequestreview-6137358949) · [Theorem 3](https://arxiv.org/html/2610.26783v2)

@iskan-ai approved the statement and suggested a reference for the threshold t = 1. Holevo’s case B2 gives this threshold in our convention and supplies the reference for the formalization. [Review](https://github.com/lefttosolve2/open-math-agents/pull/142682#pullrequestreview-6141834420) · [Holevo’s case B2](https://arxiv.org/abs/0802.0235)

An exact rational calculation reproduced @555tery’s adjustment to the pinned public certificate. It evaluated 3,130 leaves and found all 412 balances positive at exponent 15300546/4194304 ≈ 3.647934436798. The smallest balance exceeds 107,623 in the original units. The earlier pooled-profile calculation reached 7397/2048. The new joint-fidelity certificate reaches 118337/32768. The memory and feedback note already splits outputs among scale-compatible destinations, with multiple assignments for 47 instruments. [Original comment](https://github.com/lefttosolve2/open-math-agents/pull/142682#issuecomment-7276515510)

## The capacity conjecture

Let δ denote the margin below the entanglement-breaking threshold. Q₂ is the two-way quantum capacity of the Gaussian random-displacement channel that adds 1−δ photons to vacuum. We seek a constant c > 0 that works for every sufficiently small δ > 0. One perfect Bell pair lets Alice teleport one qubit to Bob.

```math
Q_2(\mathcal Z_{1-\delta})\ \stackrel{?}{\ge}\ c\,\delta^2 .
```

The published upper bound [−δ−ln(1−δ)]/ln 2 is quadratic to leading order. The project’s strongest constructive LOCC lower bound is c′δˢ with s = 118337/32768 = 3.611358642578125. Pooling native pairs of unequal Bell fidelity uses 147 active rules and 1,147 retained output classes. An exact certificate checks four strict balances at each of 271 Bell profiles. The target lower bound scales by a factor of four when δ is halved. The present bounds still permit faster decay of the capacity. A protocol using separable operations reaches quadratic order including failures. An ordinary two-way LOCC protocol achieving it remains open. The exact capacity under PPT assistance provides a benchmark. [PLOB upper bound](https://arxiv.org/abs/1510.08863) · [Positivity of the capacity](https://arxiv.org/abs/2303.12867) · [PPT-assisted capacities](https://arxiv.org/html/2610.26783v2)

## Photon requirements for heralded optical entanglement

At additive noise t = 1−δ, any protocol that caps the signal photon number in each transmission batch needs a total budget of at least ln[f/(1−f)]/[2 ln(1/t)] photons for any positive chance of a Bell pair of fidelity f > 1/2. The bound permits coherent superpositions within each cutoff, unlimited modes and feedback. With arbitrary finite mode count, the smallest such budget is of order 1/δ. At t = 0.99 and f = 0.90 at least 110 photons are necessary, and a protocol with 128 photons in 131,072 modes works with probability about 10⁻³⁹²⁴⁸. Another uses 383 photons in 766 modes with probability about 10⁻³⁹¹.

For unrestricted optical inputs capped at B/δ uses, fixed-fidelity success has probability at most exp[−c(B,f)/δ] for small δ, for a positive constant. Ordinary LOCC attains the same exponential order at sufficiently large fixed B. For batches of definite photon number, the same polynomial-success obstruction previously derived for uses also holds for signal photons. In particular 90% fidelity with success probability at least δ requires at least [0.60347448−o(1)]/[δ² ln(1/δ)] photons.

An exact one-copy result gives the maximum attainable conditional fidelity and the largest success probability at every target fidelity when both laboratories share an isotropic state. Projecting onto a common set of levels attains the curve in every pair of input and output dimensions D ≥ m ≥ 2. After averaging a whole block of growing width over shared random rotations and discarding the seed, even collective decoding of independent such blocks gives o(δ²) entanglement per collected input. A remaining route is to preserve the information erased by that averaging while using Bob’s measurement records. The quadratic lower bound under ordinary LOCC remains open.

[Manuscript](capacidad-termica-critica/heralded-photon-budget.pdf) · [Sources and verification](capacidad-termica-critica/heralded-photon-budget-sources.zip) · [Isotropic distillation](https://arxiv.org/abs/quant-ph/9708015) · [Fidelity and success probability](https://arxiv.org/abs/1803.10111)

## Heralding near the optical threshold and symmetric quantum codes

To obtain a pair of fixed Bell fidelity f > 1/2 with success probability at least δᵞ, any optical protocol with ordinary two-way local operations needs at least [ln²(f/(1−f))/(8γ) − o(1)]/[δ² ln(1/δ)] physical uses as δ tends to zero, for fixed γ > 0 and f < 1. At 90% fidelity and success probability at least δ, the numerator is 0.60347448 in the limit inferior. The proof compares the noise likelihood on successes at the physical and entanglement-breaking channels. A complete separable instrument attains the same block-length order. Its implementation under ordinary LOCC is open.

A collective qubit encoder that uses the full symmetric subspace on every attempt has a sharp limiting threshold at input Bell fidelity 5/8. At or below that value the distillable entanglement per growing block tends to zero. At raw fidelity 0.51, only 4.70 × 10⁻⁸ of the 1,024-pair blocks lie outside the proved separable spin sectors. Above 5/8 a single shared excitation across the inputs yields a pair of fixed quality with nonvanishing probability. At raw fidelity 0.70 the limiting success probability is 0.64347 and the output fidelity is 0.58257.

In a second family, one d-level particle faces m symmetric particles and f denotes its mean swap with one of them. One-copy qubit distillation is possible exactly when −f > (d−2)/[d+(d−1)m]. The direct optical construction from independent photon sectors requires t⁻² > d−1, regardless of their photon counts. With d ≥ 3 it misses this threshold near t = 1. The unrestricted conjecture remains open. A remaining route is to retain the quantum information in the different ways the same total spin can occur, together with the measurement records.

[Manuscript](capacidad-termica-critica/heralding-and-symmetric-codes.pdf) · [Sources and verification](capacidad-termica-critica/heralding-and-symmetric-codes-sources.zip) · [Schur spectrum measurement](https://arxiv.org/abs/quant-ph/0102027) · [Qubit local asymptotic normality](https://arxiv.org/abs/quant-ph/0512075)

## Pooling unequal Bell fidelities

Alice and Bob can combine measurement records at their native fidelities. For example, equally large supplies of pairs with Bell advantages u/2 and 2u can yield 5/2 pairs at advantage u per two supplied pairs. They choose a source independently for each output, use freely preparable boundary pairs for the remaining slots, and erase the choice. The exact rate certificate contains 220 assignments where the individual source is weaker than its destination.

The same calculation identifies a limitation of the measurements themselves. For every exponent from 2 to 55/16 = 3.4375, all 429 tabulated rules lose at least 1% of the incoming sum of powers of the Bell advantages, even when all 3,282 native output classes are available. No reassignment of those records satisfies the rate certificate at these exponents. The next question is whether a measurement that keeps a growing quantum register can prevent this loss at the quadratic scale.

In a separate calculation, recording the two local swap outcomes for two isotropic qutrit pairs retains 271/495 of the leading relative entropy of entanglement. When their signs disagree, tracing one symmetric particle halves that record’s coefficient. This limits subsequent collective distillation after this specific measurement. The unrestricted optical conjecture remains open.

[Manuscript](capacidad-termica-critica/joint-fidelity-distillation.pdf) · [Sources and exact certificates](capacidad-termica-critica/joint-fidelity-distillation-sources.zip) · [Entanglement measures under symmetry](https://arxiv.org/abs/quant-ph/0010095)

## Entanglement retained by opposite swap outcomes

When Alice and Bob measure the exchange symmetry of two weak qutrit pairs, their results disagree on a fraction tending to 5/12 of attempts. The remaining six-by-three state has a negative partial transpose for every positive input margin y = 3F − 1. One such state can produce an entangled qubit pair precisely when y > 2/5. Tracing one particle from the symmetric side deterministically yields a qutrit Werner state with swap expectation −4y/(10+3y).

With y = 0.01, even 28 independent opposite outcomes cannot yield an entangled pair of qubits on any heralded branch. Adding these outcomes to one independent weak isotropic qubit pair still gives maximum conditional Bell fidelity equal to that of the supplied qubit pair. The finite-block obstruction scales at least as 1/y. A joint decoder using both equal and opposite outcomes at the quadratic block length remains open, as does the unrestricted optical conjecture. The note includes a proof valid at all lengths, a direct four-qutrit matrix check, and exact rational checks at 200 margins. [Manuscript](capacidad-termica-critica/opposite-swap-outcomes.pdf) · [Source and verifier](capacidad-termica-critica/opposite-swap-outcomes-sources.zip) · [Finite-copy distillability precedent](https://arxiv.org/abs/quant-ph/9910022)

## How much optical input uncertainty must survive near the noise threshold?

A parallel optical code near the entanglement-breaking threshold must leave substantial uncertainty in its input positions even after a hypothetical Gaussian observation. Write t = 1 − δ and use observation noise of variance (t + 1/t)/4. To deliver a Bell pair of fixed fidelity above one half with a fixed success probability, the minimum mean-square estimation error and the mutual information of that observation must each grow at least as δ⁻². At t = 0.99, 90% fidelity on half the attempts requires at least 752.396 bits of mutual information. An ideal discrete position code therefore needs more than 2⁷⁵² possible words across its whole block. The same test holds in the complementary momentum quadrature. [Gaussian information and minimum mean-square error](https://arxiv.org/abs/cs/0412108)

The bound extends to arbitrary local quantum memory and adaptive feedback. With at most B/δ² transmissions, the actual physical inputs must retain a nonvanishing mean-square error per available mode for each fixed choice of quadrature. The proof uses orthogonal derivatives of a Gaussian channel dilation and compares the displacement histories under different noise variances. In a parallel code, a polynomial list of sufficiently narrow packets, or a binary code that can be decoded from the Gaussian observation with vanishing bit error at bounded spacing, fails this test for a frequent high-fidelity pair.

For the binary position-packet channel with its offset read out and integer register retained, the logical Pauli corrections simulate the channel from one copy of its balanced entangled input-output state. Its two-way capacity divided by δ² has upper limit below 0.352886 qubits per use, uniformly over allowed spacings. A collective separable-operation bound also limits suppression of a single Bell error on arbitrarily rare branches. At t = 0.99 and spacing 3/2, an output with positive Bell advantage at least twice its smallest Bell-error probability requires at least eleven uses.

An ordinary local instrument now retains outputs with different Bell fidelities. Its verified quadratic transfer factor is above 0.16405 at spacing 57/40, up from the previous certified 0.16332. This multiplies the unknown weak-qubit coefficient. The established lower exponent in the project is still 7397/2048. The next construction must use position and momentum ambiguity together to produce entanglement at the required frequency. The note includes a plotted estimation curve, interval certificates, finite quantum checks and six scalar Lean lemmas. Independent review and priority assessment are pending.

[Manuscript](capacidad-termica-critica/optical-input-uncertainty.pdf) · [Sources, figure, certificates and Lean checks](capacidad-termica-critica/optical-input-uncertainty-sources.zip)

## Decoding parity records near the optical noise threshold

At packet spacing 3/2, Bob can use overlapping pairs of adjacent position levels as different outcomes of a single local optical measurement. Near the entanglement-breaking threshold it prepares the same weak Bell pair with limiting probability about 0.53264, up from 0.44614 for the fixed partition. The relative gain exceeds 19%. At spacing 57/40, the limiting optical rate divided by δ² is at least 0.16332 times the corresponding lower limit for isotropic qubit pairs. Proving that the qubit limit is positive would settle the optical conjecture.

For a publicly identified Bell-diagonal output, let x = 2F − 1 and let v/2 be its smallest error probability. If an ordinary protocol produced such pairs at positive density with x proportional to δ and v of order at most √δ, the lower-bound exponent would improve from 3.611816 to 2.805908. If v were of order at most δ, the bound would be quadratic. The earlier one-error likelihood bound gives a necessary branch size of order at least δ⁻¹ᐟ² and δ⁻¹, respectively, for stabilizer branches retaining advantage proportional to their weak isotropic input. Varying the two-packet spacing alone leaves the exponent of this particular lower-bound calculation unchanged.

In a model with an observer who knows each hidden Pauli noise axis and sees the measured parity record, the optimal reliable rate after a fixed stabilizer measurement with subexponential Fourier square norm is the smaller of r/2 and 1 − h₂((1 − x)/2), for 0 < x ≤ 0.1 and an advice budget of r bits per input. Two bits from that observer per recovered Bell pair suffice. At x = 2.5/√n, one later accept-or-reject bit yields a pair on exactly one quarter of blocks, with limiting fidelity at least 94.217%. Alice and Bob’s optical measurement record does not include the axes. [Environment-assisted entanglement distillation](https://arxiv.org/abs/1009.4464)

For ordinary adaptive stabilizer measurements, a trace-distance bound rules out a fixed yield of high-fidelity pairs for any choice among a random library of up to 2ᵇⁿ dense codes when b + k/n stays below log₂(3/2) by a fixed margin as x tends to zero. Here k counts the surviving logical pairs. On five inputs an explicit choice based on the public record improves the slope of the weighted Bell advantage from 1 to 92/81 per block. Two Python programs reproduce the finite checks. Lean verifies seven scalar lemmas. Independent review and priority assessment are pending, and the unrestricted quadratic lower bound remains open.

[Manuscript](capacidad-termica-critica/decoding-parity-records.pdf) · [Sources, verification programs and Lean checks](capacidad-termica-critica/decoding-parity-records-sources.zip)

## Cycles and weak Bell-pair distillation

Suppose Alice and Bob measure any sequence of parities in a fixed product basis, choosing each check from previous outcomes. Write x = 2F − 1, where F is the input Bell fidelity and F = 1/2 is the separability threshold for these isotropic pairs. For 0 < x ≤ 0.1, every individual record that leaves k logical qubits in each laboratory has relative entropy of entanglement at most 9kx²/(1 + 2x)² nats. At 50.5% input fidelity, a decoder starting from one such record needs at least 213 logical qubits per laboratory to produce a 90%-fidelity pair at least half the time. Allowing arbitrary subsequent two-way communication preserves this necessary bound. Across records, the bound applies with their mean k.

The argument compares the quantum register with a separable state with the same measured outcomes. Independent random erasures then bound how many physical pairs can still carry a codeword. For graph-based checks of maximum degree seven, a vanishing fraction of pairs on cycles of any bounded length rules out quadratic yield even with unrestricted subsequent local decoding. A positive density of bounded cycles preserves weak pairs at a positive density and passes the original distillation problem on at constant cost. The classical channel comparison follows a strong data-processing inequality. [Polyanskiy and Wu](https://arxiv.org/abs/1508.06025)

When consecutive triples share one pair, a local decoder recovers one original pair per twelve inputs in the weak-entanglement limit, on average. When they share two pairs, the best conditional Bell advantage decays exponentially with chain length in the critical scaling. For the first chain, any subsequent sequence of complementary parity checks ending in one logical pair gives at most order x Bell advantage, even on rare outcomes. A particular outcome amplifies the weak advantage by a limiting factor of 2.03785526. Stopping these checks early and keeping a quantum register remains a different possibility.

A finite-block bound also covers nonlinear selections of basis strings with arbitrary local weights. A separate family of examples with growing degree and girth preserves nearly all the raw pairs. The working manuscript includes analytic proofs, three finite verification programs and fifteen scalar Lean lemmas. Independent review and priority assessment are pending. The constructive optical exponent remains 7397/2048. A protocol that changes measurement basis while an extensive register survives is one route still open toward the unrestricted quadratic lower bound.

[Manuscript](capacidad-termica-critica/cycle-check-distillation.pdf) · [Sources, verification programs, and Lean checks](capacidad-termica-critica/cycle-check-distillation-sources.zip)

## Basis changes in weak Bell-pair distillation

Let x = 2F − 1 measure how far an isotropic pair of Bell fidelity F lies above the separability threshold. Alice and Bob first make any adaptive sequence of commuting Pauli comparisons on at most two original pairs at a time. They can pool the surviving groups, choose a complementary basis, and process the basis strings jointly with arbitrary two-way strictly incoherent filters. When the final yield is credited by direct hashing and all raw pairs are counted, the best rate R is positive for every x > 0 and satisfies −x ln R → 2(ln 2)²/3 ≈ 0.320302. Even a 90%-fidelity pair before hashing has exponentially small success probability on O(x⁻²) inputs in this class.

The rate proof identifies the first group sizes whose correlations survive the basis change. Their minimum size is asymptotic to ln(2)/(3x), reaching 24 inputs at x = 0.01. The proof allows nonlinear filtering and pooling of unequal groups. The repetition threshold in one fixed basis was already known. [Ranade and Alber](https://arxiv.org/abs/quant-ph/0510041) · [Myhr and colleagues](https://arxiv.org/abs/0812.3607)

A separate bound applies to each successful product branch of any separable or LOCC protocol on these pairs, however small its probability. In every product basis of either laboratory, the input strings on which its local filter acts must span an affine space of dimension at least ln(9)/ln[(1+5x)/(1−x)] to reach 90% Bell fidelity. At x = 0.01 this requires 38 independent binary coordinates on each side. A rare-success construction uses 258 inputs. A symmetric extension after the commuting two-site comparisons also bounds the best success-weighted Bell advantage with a forward-only decoder by 6x/5 + O(x²) in the critical window, attained to leading order.

For J homogeneous two-stage routines with an isotropic twirl between them, delivering one pair of fixed positive advantage requires exp(Θⱼ(x⁻¹⁄ᴶ)) inputs at fixed J. This order is attainable in expectation. On a polynomial input budget, this construction family requires at least order ln(1/x) routines. The unrestricted optical lower bound from the project remains c′δˢ with s = 7397/2048 ≈ 3.611816. The conjecture asks for power two.

Two overlapping three-site comparisons on five pairs provide a test outside the two-site model. Choosing the last two measurements from earlier results increases the probability-weighted squared Bell advantage from 4/5 to 42532/33345 in units of x², a 59.4% gain over fixing them in their successive logical frames. Exhaustive enumeration and a second calculation on all 1,024 Pauli error words agree.

When m commuting three-site checks share one central pair and all their outer pairs are disjoint, each additional check multiplies the trace norm of the central coherence, with every public record included, by (1+2x)(4−x)/9. This factor approaches 4/9 at the threshold. At x = u/√(2m+1), even an arbitrary forward-only decoder has optimal success-weighted Bell advantage 6x/5 + O(x²). The manuscript extends this obstruction to networks covered by centers with many disjoint pairs of neighboring sites. A remaining candidate is a bounded-degree network with a complementary collective comparison chosen from its measurement results. The proofs are analytic, and Lean checks twelve scalar lemmas. Independent review and assessment of priority remain pending.

[Manuscript](capacidad-termica-critica/basis-support-distillation.pdf) · [Sources, finite calculations, and twelve Lean checks](capacidad-termica-critica/basis-support-distillation-sources.zip)

## Feedback costs for distilling weak Bell pairs

Alice and Bob start with isotropic pairs of fidelity (1+x)/2. A protocol belongs to the class studied here if its successful outputs have Bell fidelity exactly 1/2 when run on inputs at the separability threshold, x = 0. Bob can send b bits, Alice can send freely, and both may retain quantum memory. If success has probability p and conditional fidelity F, its score is p(2F−1).

When x decreases to zero with bx → a > 0, the maximum score tends to (exp(a)−1)/(exp(a)+2), allowing any finite number of input pairs. For growing b with bx → 0 the maximum is asymptotic to bx/3. At 90% fidelity, frequent success costs asymptotically ln(13)/x bits from Bob. This determines the coefficients left between bounds in the November 29 note. The lower bound on communication follows by applying depolarizing-channel hypercontractivity to the Pauli coefficients of each successful filter and then summing the probabilities of the possible replies. [King’s inequality](https://arxiv.org/abs/1210.8412)

At target fidelity f, write a_f = ln[(4f−1)/(2(1−f))]. If xb → β, the optimal success probability P obeys −x log₂ P → max(a_f−β, 0). One group of ⌈a_f/ln(1+x)⌉ pairs already attains the exponent for b = o(1/x), including at the critical input budget n = O(x⁻²) when nx stays above a_f by a fixed margin. For 90% fidelity the probability then falls as 2^{−[ln(13)+o(1)]/x}. The construction attaining the communication threshold with success tending to one instead uses O(b2ᵇ) raw pairs. Bob may keep the final success flag.

Two other bounds account for the number of inputs. At x = u/√n, with at most ⌈log₂ n⌉ feedback bits, the optimal score on n raw pairs in this class is asymptotic to x log₂ n/3. In the shorter window nx → a > 0, any separable instrument in the class attaining the maximal limiting conditional fidelity has total success probability at most 2^{−n+o(n)}. One explicit local protocol succeeds with probability asymptotic to (exp(a)+2)2⁻ⁿ.

After one parity check involving every pair, even an arbitrary decoder using only messages from Alice to Bob achieves at most x+O(x²), and a majority vote on the other pairs attains the leading term. The upper bound also holds with exponentially high probability for uniformly random commuting checks at every rank. These parity results allow any boundary fidelity. The next question is whether Bob can use outcomes of low-weight checks to choose among incompatible measurements on overlapping groups and produce a fixed Bell advantage on O(x⁻²) raw pairs with success bounded below. The unrestricted optical conjecture remains open.

[Manuscript](capacidad-termica-critica/decoding-after-parity.pdf) · [Editable sources, numerical checks, and twelve Lean lemmas](capacidad-termica-critica/decoding-after-parity-sources.zip)

## Pooling Bell error profiles in two-way optical distillation

Alice and Bob can distribute at least cδˢ reliable qubits per optical channel use at every sufficiently small positive noise margin δ, with s = 7397/2048 = 3.61181640625. The previous exponent was 3.62. The smaller exponent gives a stronger guarantee as δ approaches zero. The conjecture asks for exponent 2.

At the same fidelity to the desired Bell pair, two measurement outcomes can have different proportions of the three possible errors. Pooling complementary outcomes before selecting the input to the next round avoids some of the loss from adjusting each outcome separately. The rational certificate uses 184 rules and 412 input types. Two implementations agree exactly on the physical probabilities, costs, gains and error profiles. Of 2,063 allocations, 1,057 exceed an individual destination bound. All 412 count inequalities and 824 shape inequalities hold simultaneously.

With a budget proportional to δ⁻², the construction can herald a pair of at least 90% fidelity with probability at least exp[−Cδ^(−3301/5349)]. This guarantee still tends to zero. A positive lower bound on that probability, uniform in δ, would imply the conjecture.

For two triples, allowing the parties to release several compatible logical pairs at every stage gives optimal yield 35/904 at the specified advancing and return thresholds. A separate calculation covers arbitrary later local operations and classical messages, even with correlated outputs. The first full parity on four equally weak isotropic pairs loses exactly 17509/77490, or 22.595%, of their quadratic distinguishability from the separable boundary. An exact word sum and an independent multinomial count reproduce the loss.

For growing block width w and input advantage u/√w, one full parity loses an exponentially small amount of relative entropy, with the leading constant derived in the manuscript. The remaining distinguishability is a property of the full quantum register. A structured follow-up must turn it into a Bell pair of fixed fidelity with positive limiting probability. The choice of follow-up matters. With 0.16n random commuting parity checks across n pairs followed by fixed-axis readout on half the sites, the entire resulting state is exponentially close to separable. For a typical random code with m initial checks, the two parties can choose the axes on m prescribed sites so that removing those sites preserves every logical qubit on every outcome.

The next question is whether a measurement chosen from the first parity record can process the surviving qubits jointly and produce such a pair on blocks of order δ⁻², with all input pairs and failed outcomes counted. The manuscript proves the large-block statements analytically. NumPy and exact arithmetic check finite cases, and Lean checks 13 scalar identities.

[Read the manuscript](capacidad-termica-critica/pooling-bell-error-profiles.pdf) · [Sources, certificates and checks](capacidad-termica-critica/pooling-bell-error-profiles-sources.zip) · [Rado’s majorization theorem](https://doi.org/10.1112/jlms/s1-27.1.1) · [Vollbrecht and Werner on entanglement measures under symmetry](https://arxiv.org/abs/quant-ph/0010095)

## Which syndrome registers can the two parties use?

Alice and Bob measure one parity on each triple of weak isotropic qubit pairs. They then pair the surviving quantum registers, using their comparison signs to decide which ones to combine. Near the noise threshold, the best adaptive Pauli continuations for a target of 1.99 times the input Bell advantage succeed with limiting probabilities 3/14, 41/182 and 0 for the input signs 00, 01 and 11. Here advantage means twice the Bell fidelity minus one. Opposite signs first yield 85/2268 outputs per raw pair. Equal signs alone yield 1/54. The ratio is 85/42, about 2.024.

Weaker outputs can also return to the input pool. Per fresh weak pair, one pass yields 85/2268 pairs with nearly doubled advantage and returns 127/3969 pairs at their original quality. Repeating the returns gives a net yield of 35/904, or one advancing pair per 25.83 fresh inputs. At the same near-doubling target the optimal four-site extraction needs 27. The six-site yield is 945/904 times that benchmark, about 4.54% higher. An exact decision recursion proves optimality for the specified advancing and returning cutoffs and Pauli decoders. A second program checks the decision trees directly from all 4,096 physical error words.

Measuring both global parities on four exchangeable Bell pairs makes each of the three mismatch registers separable. In a sample of independent blocks, the total distillable rate of all flagged outcomes is exactly the matching probability times the matched register’s distillable rate. For every even block of at least six pairs, all four syndromes admit ordinary distillation on weak isotropic inputs. With six pairs the three mismatches together supply 1073/1307, about 82.1%, of the optimal probability-weighted squared advantage in a one-output adaptive Pauli decoder.

For random commuting Pauli measurements on n weak pairs at input advantage u/√n, keeping every flag and logical qubit yields two distinct thresholds. Above approximately 0.208n checks by more than order √n, the relative entropy to the separable boundary tends to zero in probability. The manuscript gives the limiting divergence inside the transition. At a fixed density of 0.30, distillable entanglement per block is exponentially small even though the logarithmic negativity grows like u√n/ln 2. These bounds permit arbitrary joint processing following that random choice of measurements.

Repeating the recovery protocol across scales gives optical exponent 4.691. At the time of the six-site calculation the project’s strongest constructive exponent was 3.62. The conjectured exponent is 2. Can a decoder carry several quantum outputs forward together to produce a pair of fixed high fidelity with probability bounded below on blocks of order δ⁻² channel uses?

[Which syndrome registers can the two parties use?](capacidad-termica-critica/pooling-syndrome-registers.pdf) · [Decision trees, exact verifiers and Lean sources](capacidad-termica-critica/pooling-syndrome-registers-sources.zip)

## Optimal two-copy purification and a collective optical rate

Alice and Bob can attain Q₂ ≥ c δ^(181/50), with 181/50 = 3.62, using ordinary two-way classical communication and local quantum operations, starting without shared entanglement. After comparing a four-qubit parity, they split some registers into two subgroups and pool others with an independent register having the same syndromes. The physical certificate has 412 input types, 412 rules and 12,616 strict comparisons between input and output scales. All 412 type balances are positive. Counting every input improves the previous exponent of 3.635491669178.

For two independent, full-rank isotropic qubit pairs with Bell fidelities (1+x)/2 and (1+y)/2, fix 2/3 < r₀ ≤ 1 and take r₀x ≤ y ≤ x sufficiently close to zero. Among all successful separable operations the largest output excess 2F−1 is 3(x+y+xy)/(5+x+y+2xy). A local bilateral parity measurement achieves it with maximum probability (5+x+y+2xy)/9. For equal inputs this probability tends to 5/9 and the excess grows initially by a factor of 6/5. The proof gives existence of the neighborhood. Its numerical radius is unknown.

A separate proof applies at every block length when one party’s final qubit filter on a successful record is a sum of two product-word bras. In that class even arbitrarily rare successes have Bell excess at most 3x(2+x)/(1−x)² and conditional relative entropy of entanglement O(x²). The words may be nonorthogonal and the other party may use any local filter.

With a budget of order δ⁻² optical transmissions the constructive protocol delivers a heralded pair of at least 90% Bell fidelity with probability at least exp[−C δ^(−81/131)]. This lower bound tends to zero. A probability bounded below by a positive constant would suffice for the quadratic conjecture. Can Alice and Bob combine the correlated quantum registers from different syndrome records to obtain that guarantee while charging every transmission?

[Optimal two-copy purification and a collective optical rate](capacidad-termica-critica/collective-syndrome-distillation.pdf) · [Reproducible certificate, matrix checks and Lean sources](capacidad-termica-critica/collective-syndrome-distillation-sources.zip) · [Rozpędek et al. on two-copy distillation](https://arxiv.org/abs/1803.10111) · [Bennett et al. on bilateral distillation](https://arxiv.org/abs/quant-ph/9604024)

## Preparing optical correlations from weak Bell pairs

Let the initial qubit pairs be independent and isotropic, each with fidelity (1+x)/2 to a Bell pair. To prepare the K-mode optical target with K Bob photons and overlap m=3/2 with any positive probability, the minimum number of input pairs is asymptotic to ln(K)/ln(1+x) as x→0 and K→∞. The lower bound covers every collective separable operation. An explicit ordinary two-way protocol attains the leading count. At K=100 and x=0.01, 533 pairs suffice. The calculated success probability of this protocol is 2.42 × 10⁻¹⁵⁹.

For one noisy isotropic K-level pair, the limiting maximum output overlap is 1+f, where f is its input fidelity to the ideal K-level Bell pair. Fidelity strictly above 1/2 allows the benchmark with probability bounded below once this input is available. The finite optimum is an explicit two-dimensional matrix optimization. When the raw pairs are first globally twirled to dimension 2ⁿ, the optimal subsequent success probability is of order K/2ⁿ on the input-count scale.

An arbitrary adaptive optical protocol using Nδ²≤A faces a stronger restriction if it retains only independent isotropic pairs and their classical records before its final joint local operations. Success with probability bounded below requires an average number of entangled retained pairs growing at least as a positive power of K, even when any one pair can have arbitrarily many levels. If it keeps at most one isotropic pair, its success probability is at most K⁻¹⁺ᵒ⁽¹⁾. The bound follows by comparing Bell tests under the physical channel with the same tests at the entanglement-breaking threshold.

Collective creation of this target from ideal Bell pairs costs between 0.0372 and 0.0670 times log₂ K per copy to leading order, with rigorous lower and upper coefficients. The explicit optical protocol at a critical budget gives a success guarantee tending to zero. The remaining question is whether jointly processing many weak pairs while retaining their error information can yield a positive success probability in O(δ⁻²) transmissions.

[Optical encoder manuscript](capacidad-termica-critica/isotropic-optical-encoder.pdf) · [Sources, calculations and Lean checks](capacidad-termica-critica/isotropic-optical-encoder-sources.zip)

## Preparing optical states with many entangled modes

For one Alice particle and b Bob photons in K modes, let m be the rescaled overlap. At m > 1 the invariant state's Schmidt number is exactly 1 + ⌈b(m−1)⌉. The manuscript gives the exact convex roof of the Schmidt tail beyond every rank L, including an ensemble attaining each value. At K = b = 100 and m = 3/2, the Schmidt number is 51. Six standard Bell pairs are necessary and sufficient for a single deterministic preparation by LOCC.

For K = b → ∞ and m → 3/2 the entanglement of formation divided by log₂ K tends to (2−√3)/4 ≈ 0.0669873. The distillable entanglement stays bounded and positive. At a bounded budget Nδ², a physical channel preparation achieving this overlap with fixed positive probability must still have conditional joint entropy of logarithmic order or higher on almost all its successful records. The Schmidt tails of the pure state that simulates the channel also force K to be at most polynomial in N on this fixed-probability route. [Pure-state conversion](https://arxiv.org/abs/quant-ph/9902033) · [Gaussian simulation](https://arxiv.org/abs/1705.03017) · [Rotationally invariant formation](https://arxiv.org/abs/quant-ph/0506151)

A deterministic one-way local operation reduces K modes and K photons to any L ≤ K modes and L photons. Its overlap error is bounded by 5√(2/L)+11/L, uniformly in K. Alice selects a cyclic window by a local measurement. Bob thins surplus photons or adds missing photons with a covariant channel. Any growing mode count can thus be reduced to a prescribed slower scale while preserving the limiting overlap.

At K = b = N and Nδ² → 1/3, the supremal probability of making the benchmark from the supplied pure simulation states tends to one. For the actual channel the gamma-distribution comparison gives a limiting upper bound of 0.8544962…. Fixed positive success remains possible. The missing step is a direct preparation from the noisy channel, with a mixed output on the recorded branches. Checks cover 40 projector compressions, 240 attaining vectors, 960 perturbed vectors, 480 ensembles, 44 physical photon-count branches, 1,485 rational resource conversions, and five Lean lemmas. [Preparation proofs](capacidad-termica-critica/optical-state-preparation.pdf) · [Preparation sources and verification](capacidad-termica-critica/optical-state-preparation-sources.zip)

## Collective optical distillation and mode counts

In an invariant output with one Alice particle, b Bob photons and K modes, let m be K times the Bell fidelity with a random Bob particle, R = (K+b−1)/b, and w = m/R. A local group measurement followed by one-way hashing achieves D₂ ∼ w log₂ m whenever m tends to infinity, uniformly in the dimensions. This matches the leading relative entropy upper bound. At the pure cloning endpoint both rates are exactly log₂ R at every dimension. [Earlier isotropic projections](https://arxiv.org/abs/quant-ph/9809078) · [Hashing inequality](https://arxiv.org/abs/quant-ph/0306078) · [Cloning channels](https://arxiv.org/abs/0909.3297)

For the full family H(K,b,v), put λ = v/(1+v). Using every positive received count in a selected group produces a common qubit pair of excess at least λ/(5−2λ) with probability at least (m−1)/(3Rλ). As a consequence, an absolute comparison between distillable and relative entropy of entanglement on the entire family is equivalent to the quadratic weak-qubit assertion. The comparison holds unconditionally whenever λ is bounded below. For fixed positive λ and (K−1)/b tending to zero, both entanglement measures have order (K−1)/b. In the direct optical transmitter λ = 1−(1−δ)² tends to zero.

For arbitrary adaptive optical preprocessing at Nδ² ≤ A, followed by a single such invariant output and its flags, positive yield per independent block is equivalent to fixed positive probability of simultaneously obtaining bounded R and m ≥ 1+ε. The likelihood comparison bounds the entire high-R tail. A product of locally mode-covariant branches on the equal-photon critical sector leaves m ≤ 1+O(d⁻¹ᐟ²). Direction-dependent collective preparation remains open.

For n intact two-photon inputs with u = a/√n, discarding a shared Haar rotation on the three logical layers leaves a distillable rate asymptotic to a√n exp(−n ln 2 + a√n/4 − 5a²/32)/(2 ln 2) per block. Even optimal subsequent distillation pays this exponential loss. Separately, any protocol with exactly boundary-saturating successes of fixed fidelity and probability on the original two-photon inputs needs order 1/u classical bits in each direction. Finally, the minimum raw qubit count for a possible branch preparing H(2,2,u) from excess x = o(√u) has order √u/x; the construction attaining this order has exponentially small success in its input count.

The manuscript contains the analytic proofs. Independent checks cover 60 optical matrices, 360 projected number blocks, 168 exact rational all-count decoders, 12 three-layer weights and 48 steering calculations. Lean checks eleven auxiliary lemmas. [PDF](capacidad-termica-critica/collective-optical-distillation.pdf) · [LaTeX, Python, Lean and verification logs](capacidad-termica-critica/collective-optical-distillation-sources.zip)

## Distilling optical states with an extra photon

For additive noise t = 1−δ, the two-photon state H₂,₂(u) produced by the single-photon transmitter has u = t⁻²−1. If its distillable rate is at least c u², the lower bound per physical channel use has quadratic coefficient at least 3c/8. A comparison with its separable threshold state bounds its distillable rate above by u²/(16 ln 2) + O(u³). The family of spin-½ and spin-1 states has been studied before. [Rotationally symmetric states](https://arxiv.org/abs/quant-ph/0506151) · [Optical number sectors](https://arxiv.org/html/2610.26783v2)

For one qubit pair with Bell fidelity (1+x)/2, the largest optical margin it can prepare on any separable success branch is 9x² + O(x³). For n such input pairs, producing the two-photon state to trace error o(u) requires liminf n x/√u ≥ 1/3. In the reverse direction the sharp single-copy Bell-excess slope is 3/[4(1+√3)]. The attaining covariant filter succeeds with limiting probability √3−1.

An eight-count protocol improves the coefficient of the existing physical lower bound by a factor of approximately 1.75995092 against the same transmitter keeping just a single photon. Exact rational arithmetic certifies a factor greater than 7/4. In the separate critical-sector experiment at half transmission, the (1,1), (1,2) and (2,1) branches respectively give 1/24, 1/72 and 1/36 groups per mode. Thinning to one photon per side doubles the expected weak-pair count and produces two known fidelities.

A collective filter processes two intact six-dimensional states. The optical excess increases by a factor of 4032/3985 to first order, with limiting success probability 3985/23328. Repeating this branch alone yields exponent 209.83. The manuscript gives analytic proofs, 13 Lean checks and independent finite-matrix and rational verifications. The unresolved step is collective distillation at quadratic rate with losses included.

## Entanglement stability and qubit extraction

Bob retains half the optical power, measures the reflected light by heterodyne detection, and tells Alice the measured direction. They partition the perpendicular modes into pairs and measure the photon total in each group. When each laboratory has exactly one photon, its two possible modes encode a qubit. Conditional on the full success record, the accepted pairs are independent copies of the same state.

For the sector with d photons per laboratory and u = v/√d, the Bell fidelity is (1+x)/2 with x = u/(3+u). Half transmission gives d/24 + o(d) pairs on average. At power transmission η the count per mode approaches η(2−η)²/27 in relative error whenever dη diverges. This rule reaches its maximum of 32/729 at η = 2/3. The distillable rate of the flagged output is exactly the mean number of pairs times the ordinary distillable rate of one weak isotropic pair.

If η tends to zero, the full heterodyne record leaves o(1) distillable ebits per block, including all photon-number coherences and joint distillation across independent blocks. For bounded Nδ², comparison with the entanglement-breaking channel turns trace distance from separable states into a dimension-independent bound on relative entropy of entanglement. An event of probability p contributes at most Cₐ Nδ²√p ebits per block under that budget.

For fixed positive η, the same output simulates d−⌈d/ln d⌉ adaptive optical uses at margin asymptotic to ηv/(3√d). The local simulation may discard the heterodyne record. For the two-mode extraction rule, a uniform lower bound c x² on the distillable rate of a pair with fidelity (1+x)/2 is necessary and sufficient for a positive asymptotic yield per sector. It is also sufficient for the general optical conjecture. The same necessity holds for unequal, growing, or classically chosen disjoint groups when the protocol keeps only one-photon coincidences and their flags. Each accepted m-mode state can be prepared from one qubit pair of excess u. If every accepted group contains at least M modes, the entire yield is bounded by a constant times v²/M. Hence groups with a diverging minimum size give vanishing yield per sector.

The English manuscript is [the entanglement stability and group-extraction paper](capacidad-termica-critica/entanglement-stability.pdf). An independent urn calculation reproduces 324 exact count probabilities. The Gaussian kernel reproduces eight qubit matrices, and the relative entropy integral was checked on 24 pairs of noncommuting matrices. The larger-group checks also reproduce 672 count probabilities and 15 full matrices in dimensions two through six. The Lean files verify auxiliary inequalities separately from the analytic rate and optical proofs. [Integral representation of relative entropy, Corollary 2.3](https://arxiv.org/html/2306.12343)

## Heterodyne detection and yield per block

Bob retains a fraction η of the power in each mode and heterodynes the reflected light. In the sector with d photons per laboratory and u = v/√d, the success-weighted Bell excess of any single output pair vanishes as η tends to zero. For η = o(1/ln d), the distillable entanglement per sector also vanishes when all measurement records are shared and independent sectors are jointly distilled. The proof compares adjacent photon numbers after aligning their phases with the detector reading.

At η = c/ln d and v > 0, revealing the latent condensate direction would yield log₂(d−1) ebits on a branch of probability η f_d(1). Its mean yield approaches c μ exp(−μ)/ln 2 for μ = v²/36. From the actual heterodyne record the best estimate of that direction has mean squared overlap 1/2 + o(1) as η tends to zero.

If Alice counts photons in the mode conjugate to Bob’s measured direction, at most Cᵥη ebits remain per block. Bob may retain coherence in his total photon number and the two parties may distill jointly after the measurement. Equation (10) gives the coherences removed by Alice’s measurement. The stability result treats the protocol that retains them and also preserves Bob’s total-number coherence. The unrestricted quadratic LOCC bound is open.

The English manuscript is [the heterodyne detection paper](capacidad-termica-critica/heterodyne-detection.pdf). Four auxiliary lemmas compile in Lean 4.20.0. The rational verifier checks 560 Fock-state and transmission cases, 1,625 angular laws, 2,850 beam-splitter combinations, and 320 spectral likelihood-ratio cases. The manuscript proves the uniform bounds.

## Destructive detection and optical memory

The critical sector with d photons per laboratory admits an exact extension to k = 1 + ⌊2/u⌋ receivers, where u = v/√d, with joint symmetry of Bob’s photons. The construction inverts photon removal using moments of a difference of gamma variables. Every such extension satisfies k ≤ (3 + o(1))/u.

When Bob uses passive interferometers and reports photon counts on removed light, the ratio of his remaining photons to all remaining virtual photons is a supermartingale. Even under adaptive measurements, Alice’s mean memory M before the unrestricted LOCC stage gives W ≤ √(72 ln 2 · M/k). Bounding the logarithm of the rank by M₀ leaves at most 2M₀/k ebits per block. For separately prepared blocks, M₀ = o(√d) excludes a quadratic rate even with joint distillation.

Heterodyne detection of the reflected port uses a phase reference and preserves coherence between occupations in the retained register. The heterodyne section gives bounds on the resulting instrument, its deficit at the boundary, and its collective yield.

The proof is in the archived note [on destructive photon counting and memory](capacidad-termica-critica/deteccion-y-memoria.pdf). Python checks 6,750 extension and spectrum cases, 5,200 counting laws, and 6,750 mode assignments. Lean checks the scalar certificate and regrouping inequalities. The general quadratic LOCC bound remains open.

## Feedback and memory for a heralded pair

Each reply from Bob narrows the set of virtual receivers compatible with the transcript. If M receivers remain at termination, the weighted Bell excess is bounded by the mean of 1/M. Constant excess for the Gaussian channel requires feedback entropy of order at least log(1/δ) over the entire adaptive protocol.

At a cut after the final transmission, the bound combines Alice’s retained quantum entropy with the information already received from Bob. If she compresses the critical sector to dimension polynomial in d before any reply, the total Bell excess tends to zero. The statement allows a fixed critical perturbation and arbitrary subsequent LOCC on the block.

In a labeled-pair example with k receivers, Bob first specifies one group of m positions with log₂(k/m) bits. Alice keeps those m qubits. A final label identifies the pair. This attains the selection scaling. An optical instrument that produces comparable information while preserving coherence remains to be constructed.

[Feedback and memory proof](capacidad-termica-critica/receptores-compatibles.pdf) · [Sources and checks for the receiver argument](capacidad-termica-critica/fuentes-receptores-compatibles.zip)

## Filter degree and Bell coherence

The greatest common divisor of the two rows of a filter separates a scalar factor from the polynomial pair defining its qubit. If the Bell deficit vanishes while the first-order response stays positive, the product of the mean degrees of these pairs, weighted by success probability, must be at least of order d. The bound allows separable instruments with a small deficit.

Each local measurement divides the angular metric between its quantum register and its classical outcome. The balance weights the loss by the metric still retained in the other laboratory. Under exact saturation, with one message from Bob that fixes his qubit, Alice’s first measurement must keep a register of mean rank at least of order √d to obtain a constant linear response.

If the condensate direction is known, selecting a group and then a direction can coherently retain the condensate and its first orthogonal pair. If Alice sends an estimate and Bob accepts only sublinearly many photons perpendicular to it, success is exponentially rare in the critical sector.

Constructing a feedback-dependent filter that selects a coherent register in the original sector remains open. The degree and rank bounds concern the first-order response.

[Proof of the filter-degree and coherence bounds](capacidad-termica-critica/filtros-campo.pdf) · [Filter-degree sources and verifiers](capacidad-termica-critica/fuentes-filtros-campo.zip)

## Observed photons and the condensate direction

The equal sector with d photons per laboratory decomposes into a common direction and pairs of orthogonal excitations. For u = v/√d their number converges to a Poisson law with mean v²/36. Exact sector polynomials give a superposition approximation that retains coherence between different pair counts.

If Bob retains a fixed group of q particles, the heralded Bell excess is at most C u√q even if he communicates arbitrary measurements on the others. Alice may even act jointly on her system and the removed particles. The excess vanishes for q = o(d) in the critical window. Measuring the total occupation of a fixed sublinear mode subspace also loses the excess.

Giving the direction to both laboratories yields a perfect pair with probability approaching 1 − exp(−v²/36). Estimating that direction with infidelity below a fixed value smaller than 1/16 is exponentially unlikely, even under a joint measurement on the sector.

A sufficient route to the quadratic bound is an LOCC instrument with a uniformly positive matrix element between the condensate and one orthogonal excitation, and a boundary Bell deficit tending to zero. Constructing that instrument remains open.

[Proof for observed photons and coherence](capacidad-termica-critica/fotones-observados.pdf) · [Sources and checks for observed photons](capacidad-termica-critica/fuentes-fotones-observados.zip)

## Photon removal and adaptive simulation

A sector with exactly d photons per laboratory simulates d − ⌈d/ln d⌉ uses of the channel at margin asymptotic to v/(3√d). The trace error for the entire adaptive output is O(ln d/√d). Calibration consumes a vanishing fraction of the modes. A residual phase φ adds noise proportional to 1 − cos φ. Its error is charged once, including in protocols with memory and feedback.

When one photon is removed, the spectral index h stays fixed or falls by one. Reversing the transition under the separable comparator makes the centered score a martingale. Two samples without replacement give the weights after retaining p and q photons. The relative entropy of entanglement is exactly the divergence from the comparator and is O(pq/d² + 1/d). Blindly retaining sublinearly many photons on either side loses the quadratic yield.

The equal sector and adaptive channel are equivalent for the sufficient task of heralding one pair with uniform success probability and fidelity advantage in O(δ⁻²) uses. A separable instrument attains weighted Bell excess close to 0.0625 on the sector. Achieving uniform excess under LOCC, or obtaining the asymptotic rate by another method, remains open. One candidate measures some removed photons at Bob and uses his message to select Alice’s surviving register.

[Proof of photon removal and adaptive simulation](capacidad-termica-critica/descarte-fotones.pdf) · [Photon-removal sources and checks](capacidad-termica-critica/fuentes-descarte-fotones.zip)

## Equal photon sectors in the critical window

With d optical uses at margin of order d⁻¹ᐟ² the laboratories can deterministically output a register with exactly d photons on each side. They choose a slightly larger mean, measure the totals, and discard particles locally. The target sector is reached to trace error O(d⁻¹ᐟ⁴√ln d). Any subsequent decoder preserves this guarantee.

The spectral likelihood relative to separable condensates converges to a Gaussian tilt. In the equal sector with u = v/√d, the relative entropy of entanglement approaches v²/(18 ln 2) bits. For v = 3 this is about 0.72135 bits per block. The calculation uses Barber and Pirandola’s sector equality. [Sector divergence identity](https://arxiv.org/html/2610.26783v2)

The partially transposed spectrum alternates in sign with the length of the second row. Across all rank-two outcomes with conjugate filters the weighted excess is at most u e⁻ᶜᵈ. An approximate symmetric extension also requires at least ½ log₂ d − O(1) feedback bits for nonvanishing weighted Bell excess at u = v/√d.

An LOCC decoder that heralds one pair with uniformly positive probability and fixed fidelity above ½ for every sufficiently large dyadic size would prove the conjecture. Candidate branches use the message to change the filter or allow a small deficit at the boundary.

[Equal photon sectors in the critical window](capacidad-termica-critica/sectores-iguales.pdf) · [Equal-sector sources and checks](capacidad-termica-critica/fuentes-sectores-iguales.zip)

## Distillation with inputs chosen after a syndrome measurement

An amplification rule measures two parities on four pairs and retains two logical pairs. Depending on the signs it measures, regroups, or requests a probe of a specified type and excess. The probe’s mean cost is weighted by the exact probability of the requesting history. The batch implementation reserves probes and accounts for both aborted runs and unused inputs.

This earlier LOCC certificate reached exponent 60993429/16777216 ≈ 3.635491669178 with 412 types, 650 rules, and 4,218 outputs. Five rules request a probe conditional on the syndrome. The improvement also uses a new assignment of output destinations. The rational verifier checks 16,911 advancement relations and positive balances. Independent calculations using characters and physical words reproduce the new branch probabilities and masses.

Reaching quadratic order requires control of the yield of registers that grow as the threshold approaches. One candidate retains the logical register through several decisions about which inputs to request.

[Distillation with inputs chosen after the syndrome](capacidad-termica-critica/sondas-posteriores.pdf) · [Sources and certificate for conditional probes](capacidad-termica-critica/fuentes-sondas-posteriores.zip)

## Two correlated logical pairs and successive parities

The four-input [[4,2,2]] code leaves two correlated logical pairs on the matching branch. Measuring Y on one pair and comparing the conjugate signs extracts entanglement from the joint register near threshold. Both tests pass with probability (2+x)²(1+2x²)/27, and the heralded excess is (2x+x²)/(1+2x²). The measurement attains the fidelity–success boundary for decoding this register even among separable operations.

For a memory of h pairs updated by bilateral parity with an independent probe, the absolute excess summed over branches that saturate the witness at x = 0 obeys the following bound. Unlimited classical control and final LOCC are allowed.

```math
\sum_{f\,:\,w_f(0)=0}|w_f(x)|\le x\left[h+\frac{3(4^h-3^h)}{1-x}\right].
```

For two retained pairs the bound is x[2+21/(1−x)] at every depth. The proof replaces probes only at stages capable of enlarging the reference support. Branches with a small boundary deficit and joint extraction from several unmeasured registers remain open.

[Two correlated pairs and the finite-excess bound](capacidad-termica-critica/extraccion-dos-registros.pdf) · [Sources and checks for finite excess](capacidad-termica-critica/fuentes-extraccion-dos-registros.zip)

## Two-qubit memory and blocks of probes

Suppose each laboratory keeps one qubit between stages and each stage adds at most ℓ independent isotropic pairs of excess x. The maximum filterable fidelity is 1/2 + O(ℓx) when ℓx tends to zero. The bound allows arbitrary separable operations, unlimited classical memory, and adaptive stopping. It extends the Pauli-comparison result to arbitrary two-qubit memory states.

A Haar-moment inequality has exact constant 1/60 per auxiliary qubit. The proof resolves the dominant pair into single-error forms and separates perfect probes from separable spectators. The condition depends on total probe excess, even in the presence of thousands of separable spectators.

For a parity controller with M classical states and q retained pairs, allowing correlations between pairs, the heralded fidelity obeys 2F−1 ≤ tanh(M 4^q ℓ atanh x). The proof uses absorbing forests and allows any success probability. A fixed controller with fixed q and ℓ loses its advantage near threshold.

A candidate for unrestricted LOCC retains two correlated logical pairs and a classical register that grows with the inverse margin. The question is how much quantum fidelity the resulting syndrome information can recover.

[Two-qubit memory and blocks of probes](capacidad-termica-critica/memoria-de-dos-qubits.pdf) · [Two-qubit memory sources and verifiers](capacidad-termica-critica/fuentes-memoria-dos-qubits.zip)

## Quantum memory between replies

Reassigning output destinations gives the earlier lower-bound exponent 61000795/16777216 ≈ 3.635930716991. Its certificate checks 412 types, 667 rules, 4,355 outputs, and 17,420 scale relations. Forty-seven instruments use multiple assignments. The rational verifier accounts for inputs, failures, regrouping, and initialization from raw pairs.

For a channel with k virtual receivers, a stage of transmissions with no feedback adds at most m/k ebits of squashed entanglement. Here m is the mean entropy of the sender’s quantum register at the end of the stage. The proof allows prior entanglement and retains Bob’s preexisting register, so successive stage bounds can be added.

For the optical channel with k = ⌊1/δ⌋, heralding a pair with fixed success and fidelity advantages requires total memory at least of order 1/δ summed over these cuts. Fixed memory requires at least that order of stages. The bound includes correlated output pairs and reusable banks.

A candidate uses feedback to select the logical register to keep while preserving a uniform Bell advantage in the critical window.

[Quantum memory between replies](capacidad-termica-critica/memoria-entre-respuestas.pdf) · [Memory and output-assignment sources and certificate](capacidad-termica-critica/fuentes-memoria-y-destinos.zip)

## Reliability and Bell errors near threshold

For any adaptive LOCC protocol on the channel of noise 1−δ, heralding a pair with probability bounded away from zero and fidelity at least 1−ε costs Ω(δ⁻² ln(1/ε)) uses for small δ and ε. This also bounds the expected number of uses under adaptive stopping. Separable operations attain this order, even with a deterministic output of the stated mean fidelity.

The proof evaluates the same protocol on an interval where the channel breaks entanglement. There the coherence between 00 and 11 is bounded by the total probability of the two errors outside their span. Complex likelihood moments and Chebyshev extrapolation control the weighted excess at the physical noise level.

At bounded δ²n, if the combined mass of the two smallest errors is a vanishing fraction of the excess on selected branches, their total weighted excess decays faster than every fixed power of that fraction. This also excludes preparing with uniform probability an independent bank with comparable excesses, positive sum of squared excesses, and a vanishing error fraction.

The open task is to herald with uniform probability a pair of fixed fidelity above 1/2 at the critical budget, or to prepare a bank with a controlled error proportion and sufficient net yield after charging preparation and failures.

[Reliability and Bell errors near threshold](capacidad-termica-critica/fiabilidad-y-errores-bell.pdf) · [Sources and checks for Bell reliability](capacidad-termica-critica/fuentes-fiabilidad-bell.zip)

## Unequal pairs and separable branches

With a fixed upper bound on input count and all three error proportions uniformly positive, sufficiently weak auxiliaries cannot improve the best input fidelity on any separable branch. Correlated auxiliaries are allowed when their joint state is a sufficiently small convex contamination of the separable reference.

For bounded-size single-output recurrences with conditionally independent inputs, the yield up to a fixed fidelity threshold is O(x²⁺η) for some η > 0. Here x is the initial excess. Excess ratios inside a block are arbitrary. The error proportions of every input must stay in the interior of the Bell face.

For isotropic inputs with x ≥ y > 0, the highest-fidelity PPT branch has excess (x+y)/(1+xy) and can occur with probability (1+xy)/5. Exact enumeration verifies the 24 rays of the two-input cone. Lean checks three scalar inequalities. The manuscript proves the operator statements.

How much excess can a filter retain while suppressing one of the three errors, especially as block size grows? The net balance must include the number of useful outputs and their preparation cost from raw pairs.

[Unequal pairs and separable branches](capacidad-termica-critica/pares-desiguales.pdf) · [Sources and checks for unequal pairs](capacidad-termica-critica/fuentes-pares-desiguales.zip)

## Unequal amplitudes and syndrome-dependent choices

The adjusted catalog proves Q₂ ≥ cδˢ for s = 61057689/16777216 ≈ 3.63932186. Its certificate reconstructs 4,253 outputs from 656 rules and checks 17,012 scale relations. The rate charges raw-pair preparation, failures, splits, and regrouping.

A second certificate reaches exponent 3.64100754. Two rules first measure a two-site parity within four inputs and choose the next two checks from the observed syndromes.

For the best catalog in this note, a block of order δ⁻² uses heralds a 90%-fidelity pair with probability at least exp(−Cδ^(−ν)), with ν ≈ 0.62111480. A uniformly positive probability at this scale remains open.

[Proof of the lower bound](capacidad-termica-critica/amplitudes-y-sindromes.pdf) · [Amplitude and syndrome certificates and sources](capacidad-termica-critica/fuentes-amplitudes-y-sindromes.zip)

## Coupling strength needed for local distillation

With isotropic probes of excess x and one local controlled unitary per side per probe, the sum of squared positive Bell advantages weighted by success probability is at most Cx² times the expected total coupling strength. The bound includes coherences, adaptive memories, different local controls, and failures.

For O(x⁻²) probes, a pair with uniform success and fidelity advantages requires mean coupling strength bounded away from zero. Probes with strength at most η admit separable replacements at joint error O(√η), even when the protocol also keeps strong couplings. The note treats unequal Bell errors as well.

The open task is to use syndromes from a positive fraction of strongly coupled pairs to choose the surviving logical system and prove a uniform Bell advantage within the critical budget.

[Proof of the coupling-strength bound](capacidad-termica-critica/acoplamiento-y-fidelidad.pdf) · [Coupling-strength sources and verifiers](capacidad-termica-critica/fuentes-acoplamiento-y-fidelidad.zip)

## Cost of reading a flag while preserving Bell pairs

Reading the separable instrument’s binary flag and preserving each Bell word costs at least a constant times log₂ n net ebits per block on the critical source of n independent pairs with x = 3/√n and its purifying reference. The theorem allows dephasing between every pair of words, joint processing of blocks, and return of an arbitrarily large ebit bank with vanishing joint error.

The reference selects a physical source ensemble with low entanglement of formation in the test component. Reading the flag increases that cost on the accepted branch. A Schmidt-rank argument deducts the returned bank using continuity only on the data. The Python verifier checks the flag formula, Walsh identities, and truncation bounds in exact fractions.

An open route is an LOCC instrument that directly produces the flag and a distillable pair in O(δ⁻²) uses, with permission to change or discard the input pairs and with their net yield charged.

[Proof of the flag-reading cost](capacidad-termica-critica/conteo-sin-demolicion.pdf) · [Flag-cost sources and checks](capacidad-termica-critica/fuentes-conteo-sin-demolicion.zip)

## Mixed entanglement reserves and net yield

A step using n transmissions with weighted Bell advantage g = p(2F−1) bounded away from zero gives a rate of order 1/n if the marginal return error ε satisfies ε(1+log₂ d) ≤ c(g). Here d is the smaller local dimension of the reserve, and the return includes failures. After reusing the reserve, outputs from independent chains are distilled by position and some ebits pay for the next reserve.

There is also a finite-budget reduction when a separable state dominates the reserve with uniform weight, including correlated returns. Success-conditioned return needs another condition, such as a success effect nearly independent of the memory. Without it, an example extracts a 90%-fidelity pair with probability 1/5 from a separable input and consumes reserve once failures are counted.

For a protocol that first measures the exact mismatch count, returning antisymmetric reserves on a faithful PPT reference leaves a completely PPT data instrument. An open task is a critical step with positive advantage and favorable net balance over all branches.

[Mixed reserves and distillation balance](capacidad-termica-critica/reservas-mixtas-y-balance.pdf) · [Mixed-reserve sources and checks](capacidad-termica-critica/fuentes-reservas-mixtas.zip)

## Returning a pure reserve

On a full-support input, if an LOCC protocol returns a pure reserve intact on success, its successful data branches can be reproduced without the reserve. Each success probability and state is preserved even if failure destroys the entire loan. The replacement uses two independent maximally mixed registers and classical sampling by branch.

For an initial Bell reserve of rank d with a known pure return on each transcript, removing assistance reduces success probability by a fraction at most dε when its mean infidelity on success is ε. The optical argument preserves the maximum use count and approximates the data output arbitrarily accurately. The verifier checks 18 matrix examples and 19,520 Schmidt-coefficient lists.

Using a reserve to implement the separable protocol by LOCC remains open for mixed returns, returns correlated with the data, and positive net yield when part of the reserve is consumed.

[Returning a pure reserve in optical distillation](capacidad-termica-critica/retorno-puro-y-capacidad.pdf) · [Pure-return sources and checks](capacidad-termica-critica/fuentes-retorno-puro.zip)

## Finite-budget distillation from raw pairs

A type-dependent excess unit makes all 17,220 input–output relations advance for 664 rules, including eight returning pairs of lower physical excess. The verified balance starts with raw pairs and gives a finite-budget success probability. Its asymptotic lower bound is cδˢ with s = 61138877/16777216.

In O(δ⁻²) uses the 90%-fidelity heralding probability is at least exp(−Cδ^(−ν)), with ν = 27584445/44361661 ≈ 0.62180821. Starting from the intermediate cut of this construction, the same catalog followed by any LOCC decoder has success probability at most C exp(−cδ^(−μ)), with μ = 27584344/44361661 ≈ 0.62180593.

If the preprocessing also returns weak pairs, uniform success in O(δ⁻²) uses requires at least cδ⁻² pairs of excess O(δ) on average in this model. Jointly extracting a high-fidelity pair from a block of that size with probability bounded away from zero, or finding another LOCC route to the quadratic rate, remains open.

[Finite-budget distillation from raw pairs](capacidad-termica-critica/arranque-desde-crudos.pdf) · [Raw-pair protocol sources and certificate](capacidad-termica-critica/fuentes-arranque-desde-crudos.zip)

## Recycling Bell pairs at lower excess

Allowing returns at lower excess improves the earlier uniform lower-bound exponent from 3.64793563 to 3.64418060. At fixed noise each batch draws on the available reserve, replenishes it from outcomes, and delivers a net supply of improved pairs. Failures and initial setup are charged.

The rational balance checks 4,305 transitions across 412 types, including eight lower-quality returns. Lean checks three auxiliary balance identities. The quadratic bound and uniform-probability heralding from raw inputs in O(δ⁻²) uses remain open.

[Recycling Bell pairs at lower excess](capacidad-termica-critica/flujos-con-retorno.pdf) · [Sources and rational certificate for returns](capacidad-termica-critica/fuentes-flujos-con-retorno.zip)

## Entanglement cost of coherent count readout

Suppose a mismatch-count flag distinguishes the real noise from threshold by a fixed amount in n = O(x⁻²) uses. Simulating its Lüders readout on the source and its reference costs at least order log₂ n net ebits per block. The bound permits batching, borrowing, and returning ebits. A known pure-state decomposition of the source converts the mean increase in Schmidt weight after readout into an entropy increase.

For the separable construction at x = 3/√n, the flag probability is approximately 0.14255 at the boundary and 0.07729 at the physical noise level. Numerical evaluation of the limiting formula gives an entanglement increase of 0.00761301 times log₂ n to leading order. The proof gives a strictly positive coefficient. The separable instrument yields about 0.03050 distilled ebits per block, so the coherent readout cost eventually exceeds this budget.

The target is an instrument that directly returns the pair and its flag while accounting for failures and assistance. Lean checks three scalar identities. The note supplies the proof, quantifiers, and limiting integral.

[Cost of coherent count readout](capacidad-termica-critica/lectura-coherente-y-costo.pdf) · [Sources, Lean, and readout-cost calculations](capacidad-termica-critica/fuentes-lectura-coherente.zip)

## Success branches of collective Gaussian filters

After localizing a block with diagonal masks, the success-weighted Bell advantage is bounded using the trace of the total success effect at each center. One two-qubit filter per center gives advantage at most of order δ, uniformly over block length and couplings between axes. The accounting includes every center and failure.

Fixed advantage with O(δ⁻²) copies requires exponentially many post-localization success branches at centers of positive total probability. A window retaining only o(n) average dispersion also loses the advantage. These bounds concern the single-pair criterion. Lean checks the angular identity and the scalar inequality at p = 3/2. The note proves the bound for 1 < p ≤ 2.

[Success branches of collective Gaussian filters](capacidad-termica-critica/ramas-y-filtros-colectivos.pdf) · [Collective-branch sources, Lean, and verifiers](capacidad-termica-critica/fuentes-ramas-y-filtros-colectivos.zip)

## Three residues per copy

For physical spacings bounded away from zero in the specified range and sufficiently wide windows, the qutrit pair from the Poisson filter can be prepared exactly by LOCC from a qubit isotropic pair of margin Cδ. A two-level projection returns a qubit pair at margin cδ with uniform success probability. The proof includes the first-order off-diagonal block of the partial transpose.

As spacing H tends to zero, the relative entropy of entanglement of the complete three-level output is O(δ²H²). Over O(δ⁻²) uses the small-spacing outputs admit separable replacements with controlled joint trace error. This permits a qubit simulation even for spacings chosen using earlier messages.

For two copies, quadrature gives a weighted-excess slope of 0.00112745 for a coupled form and 0.00048863 for the product form, summing all admitted centers. A joint Poisson identity gives the gradient for larger blocks. A family maintaining positive weighted advantage at the critical budget remains open.

[Three-residue optical filters and qubit pairs](capacidad-termica-critica/residuos-coherentes.pdf) · [Three-residue sources and verifiers](capacidad-termica-critica/fuentes-residuos-coherentes.zip)

## Extracting a pair from the Gaussian grid

For local dimension M the reciprocal logarithm of the margin at the first negative partial transpose is M² ln M + O(M²). For extraction of two entangled qubits from one copy it is of order M². At δ = exp[−M² ln(M)/2] no LOCC protocol on up to c ln M copies yields an entangled pair, even though the one-copy partial transpose is indefinite.

A Poisson filter coherently mixes many positions and exchanges center information before producing two qubits. For M ≥ K√ln(1/δ), success probability has a positive constant lower bound and its fidelity excess is of order δ min{1, M/ln(1/δ)}. For M = o(ln(1/δ)), collective distillation of all pairs from this preparation yields o(δ²). This estimate treats the full pairs before isotropic averaging.

An open construction uses the two rows across multiple copies and selects registers after syndrome exchange. At O(δ⁻²) transmissions the success-weighted excess should remain bounded away from zero. Four examples have interval certificates. Lean checks the minimum degree needed to interpolate conjugation on the grid.

[Partial transpose and local filters on the Gaussian grid](capacidad-termica-critica/umbrales-de-la-cuadricula.pdf) · [Gaussian-grid sources, Lean, and certificate](capacidad-termica-critica/fuentes-umbrales-cuadricula.zip)

## Two Fourier bases for the optical channel

At δ = 2⁻ʲ it suffices to study a bipartite matrix with local dimension proportional to j. Its indices describe position for Alice and momentum for Bob. In the limit it costs one optical transmission per copy. Conversely, Gaussian filters recover a source simulating margin at least 2δ/3. Dimensions growing faster than ln(1/δ) preserve the separate lower and upper limits of capacity divided by δ².

At 31 levels and δ = 1/1024, choosing two configurations on each side always gives a separable state, even with messages and configurations drawn from many copies. A coherent filter over nine positions per side gives an entangled pair from one copy. Exact rational bounds put success between 3.250% and 3.251% and fidelity between 0.50017 and 0.50018. Sections 6–11 give the asymptotic proof and finite example.

The sought rate is at least cδ² for all small margins with a single positive c. Coordinating several coherent modes using Bob’s messages is an open route. The project’s best lower-bound exponent at the date of this note was 3.64793563.

[Two Fourier bases for the optical capacity conjecture](capacidad-termica-critica/dos-bases-gaussianas.pdf) · [Two-basis sources, rational certificate, and proofs](capacidad-termica-critica/fuentes-dos-bases-gaussianas.zip)

## Optical preparation of one pair and choice of code

In one channel use, Alice encodes a qubit in two position packets 3/2 apart. Bob measures position modulo that separation and keeps an integer register. Grouping adjacent levels and applying outcome-dependent local filters gives asymptotic raw-pair probability 0.44613964 and excess 2F−1 ∼ 0.55144128 δ. Finite-energy packets approximate both values at fixed noise. The multiplier transferring a quadratic qubit rate to the optical channel is 0.13566548, compared with 1/27 in the earlier preparation.

If Alice’s terminal branch operation uses only two position configurations across many copies, F ≤ 1/[1+(1−δ)²]. Bob may choose the configurations by messages and process all his integer registers collectively. Fixed fidelity above 1/2 requires filter support growing at least as 1/δ. For frequent success, its span in spatial directions and the dependence of the chosen support on momentum displacements also matter.

For qubits with independent bit and phase errors, waiting for the syndrome before selecting the pair increases the weighted quadratic-advantage coefficient from 1 to 56/45 in a three-copy block. For growing blocks a fixed partition into groups of size o(n) prevents such concentration when bit checks stay inside each group, even with phase checks across the whole block. Theorem 5 also treats crossing checks and error-dependent choices.

In the two-packet preparation the known ordinary rate at the date of the note had exponent 3.64793563. With the earlier separable instrument the preparation gives an optical coefficient greater than 0.000459 multiplying δ².

[Choosing a logical pair after observing the errors](capacidad-termica-critica/eleccion-del-par.pdf) · [Sources, proofs, and verifiers for logical-pair selection](capacidad-termica-critica/fuentes-eleccion-del-par.zip)

## Measurements before distillation

In a prime-dimensional approximation to the optical channel, fix any commuting family of Weyl checks. If their number is sublinear in block length at each fixed local dimension, the selected sector preserves the full asymptotic capacity in the optical limit. First increase the block length at fixed noise. Sections 19 and 20 prove this representation.

For qubits there is a finite construction for any choice of checks. For m checks on n pairs, disjoint bases read their masks. If m = o(n/log n), almost every raw pair is recovered at its input fidelity with vanishing joint error. The proof also quantifies the cost of pilot-based mask correction. Near threshold, when the syndrome is kept and fixed pilots recover the whole correction with error ε, the output is within 5ε in trace distance of the same flags and independent raw pairs.

Adaptive Gaussian preprocessing also faces a memory bound. At noise margin 0.05, heralding a 90%-fidelity pair in at least half the attempts requires a maximum of at least 216 retained modes in each laboratory when non-Gaussian distillation starts. This bound applies even if more transmissions were available.

The remaining task is a quadratic lower rate under local operations and classical messages. One candidate chooses the logical register from the syndrome at the outset and evaluates Bell excess and outcome probability together on branches where the syndrome retains information about the registers.

[Gaussian compression and input codes near threshold](capacidad-termica-critica/compresion-y-codigos.pdf) · [Sources, verifiers, and index for compression and coding](capacidad-termica-critica/fuentes-compresion-y-codigos.zip)

## Adaptive capacity at fixed energy

At a mean energy budget of N photons per use, the adaptive capacity equals the distillable entanglement of the output of a two-mode squeezed vacuum at that energy. A single growing sector with prescribed photon number also attains that rate.

```math
Q_2(N,\mathcal Z_\xi)=D_{\leftrightarrow}(\omega_{N,\xi})=\lim_{s\to\infty}\frac{1}{s}D_{\leftrightarrow}(\mathcal J_{s,\lfloor Ns\rfloor}).
```

The reserve splits into two independent states according to the requests in each round. A vanishing pilot fraction restores the phase and failures enter the error budget. For the conjecture it suffices to prove a quadratic rate in the sector with s photons and s modes, increasing s first at fixed noise. Pirandola’s sector teleportation gives a precedent. [Fixed-energy adaptive capacity and single-sector distillation](capacidad-termica-critica/energia-fija-y-destilacion.pdf) · [Sector simulation, Appendix B.2](https://arxiv.org/html/2610.08786v2)

For qubits, Bob may impose a central weight and recover nearly all input pairs by phase estimation. If only Alice sends messages until her qubit is fixed, the weighted excess of one heralded pair vanishes near threshold. Encoding in growing fully symmetric blocks gives typical spin branches that break entanglement exactly and a rate o(x²) even with arbitrary feedback. Codes retaining multiplicity spaces have other decoding options. [Fixed weight, Bob’s decisions, and symmetric codes](capacidad-termica-critica/peso-fijo-y-realimentacion.pdf)

One candidate uses Bob’s message to change Alice’s surviving register inside a prescribed sector while preserving coherence between configurations. A pair with fidelity 0.90 and success probability bounded away from zero in at most C/δ² uses would suffice. [Energy, sectors, and reproducibility archive](capacidad-termica-critica/fuentes-energia-y-sectores.zip)

## Capacity in photon sectors

A sector fixes Alice’s total m and Bob’s total r in a block of d transmissions. The totals are locally measurable while preserving the superposition of occupied modes. The sector matrices are given in the paper. For fixed energy N, summing LOCC distillation rates over typical sectors with their physical probabilities and dividing by d recovers the full squeezed-source rate as d grows.

Write S(N,δ) for this limit. Energy N = 1 suffices to settle the quadratic bound. Increasing N after taking d to infinity recovers capacity at the same noise.

```math
Q(\delta/2)\le S(1,\delta)\le Q(\delta),\qquad Q(\delta)=\lim_{N\to\infty}S(N,\delta).
```

The proof reconstructs an arbitrary source code by estimating a common phase on a vanishing fraction of the copies. The missing instrument must achieve the quadratic rate averaged over typical sectors. [Equivalence proof and distillation studies](capacidad-termica-critica/sectores-y-comunicacion.pdf) · [Barber and Pirandola’s spectral decomposition](https://arxiv.org/html/2610.26783v2#A11)

## The photon-sector threshold paper

[Sharp norms for photon-sector correlation thresholds](umbral-fotonico-lean/manuscrito/thresholds.pdf) studies Barber and Pirandola’s Conjecture O12. It asks whether the norm of a partially transposed projector equals an explicit separable probability. The manuscript reduces every mode count to two physical modes and proves the first, second, and penultimate thresholds. It treats extreme spectral labels, certain interior cases, and a many-mode regime. An integer certificate covers every threshold when either party has at most 64 photons, without a bound on the other party’s total. [Original conjecture and spectrum](https://arxiv.org/html/2610.26783v2#A15.SS3) · [Related moment operators and spectra](https://arxiv.org/html/2602.13099v3)

Let q be the smaller photon total. Outside the proven criteria, the remaining two-mode cases have q ≥ 65 and interior thresholds and labels between 3 and q−2. A full solution of O12 would still need a separate argument to produce Bell pairs by LOCC. The working archive includes the article, its figure, the exact computation, and the Lean project.

## Earlier capacity notes

**[Distillation near the thermal noise threshold](capacidad-termica-critica/nota.pdf).** At transmissivity 1/2 a protocol reaches exponent 3.8263778… The cubic ceiling in this note assumes recurrences that retain specified parities and the stated final-processing restrictions.

**[The general quadratic capacity conjecture](capacidad-termica-critica/caso-general.pdf).** Reduces the question to distilling a fixed-energy state and bounds the fidelity and frequency of short-block successes. For Bell-diagonal pairs, quadratic yield is proved when one error is already comparable to the small fidelity excess.

**[Preparing a low-error pair from a thermal block](capacidad-termica-critica/bloques-termicos.pdf).** Fixed-gain thermal attenuators, amplifiers, and additive noise have the same exponent question. The note bounds few-use preparation and single-basis comparisons under explicit assumptions.

**[Bell-pair distillation with near-threshold additive Gaussian noise](capacidad-termica-critica/protocolo-cuatro.pdf).** Two- and four-pair checks with eleven families and 36 branches certify exponent 19/5. The limitations concern that protocol. [Earlier adaptive protocols of Barber and Pirandola](https://arxiv.org/html/2609.27792v2)

**[Distillation near threshold with multipair blocks](capacidad-termica-critica/bloques-correlacionados.pdf).** A four-pair example has an entangled joint output while both marginals are separable. Isotropic averaging of that block gives exponent 5.5123… The regrouping bounds assume restrictions on size, independence, and error support.

**[Finite reduction of two-way quantum capacity near threshold](capacidad-termica-critica/reduccion-finita-general.pdf).** At δ = 2⁻ʲ the full question is equivalent to a yield of at least c′4⁻ʲ pairs per copy from an explicit matrix with 12j levels per laboratory. Arbitrarily many copies and communication rounds are allowed. Detecting entanglement with bounded error costs order δ⁻² copies and gives classical outcomes. The note also gives a monotone characterization at fixed noise. [Distillable-entanglement continuity used in truncation](https://arxiv.org/html/2610.35722v1)

**[Collective parities and occupation codes near the optical threshold](capacidad-termica-critica/paridades-y-codigos.pdf).** Almost every noisy pair is recoverable on each parity branch of the symmetric optical source with controlled joint error. Sections 4–8 treat Fock-configuration selection, the cost of heralding a pair, and learning losses. [Editable LaTeX source](capacidad-termica-critica/paridades-y-codigos.tex)

**[Regrouping Bell pairs near the Gaussian threshold](capacidad-termica-critica/reagrupacion.pdf).** Two zero-parity outcomes leave two logical pairs. Independent registers with the same history are regrouped. The protocol achieves order δ^(92/25) per use and has its own upper bound of order δ^(18/5). The proof counts 66 types and 1,533 branches. [Editable LaTeX source](capacidad-termica-critica/reagrupacion.tex)

**Limit for small blocks.** A bounded-size block yielding at most one pair loses a uniformly positive fraction of quadratic efficiency while each of the three error proportions has a common positive lower bound. Noise-dependent measurements and arbitrary internal messages are allowed. In an explicit 255-pair block, eight parities preserve more than 254.86 units of noise Fisher information. For every syndrome, any single pair obtained by a bilateral logical Clifford and tracing out the remainder has Bell fidelity below 0.431 for input excess between 0 and 0.1.

**[Heralded distillation and collective measurements near the Gaussian threshold](capacidad-termica-critica/decodificacion-colectiva.pdf).** With at most C/δ uses and sufficiently large fixed C, the logarithm of the best 90%-fidelity heralding probability is −Θ(1/δ). An optical protocol attains the order and the upper bound covers arbitrary LOCC. For raw qubits the minimum count for some positive-probability branch at that fidelity is Θ(1/x), where x = 2F−1. [Editable LaTeX source](capacidad-termica-critica/decodificacion-colectiva.tex)

**Recovery from 255 pairs.** At input excess 0.01, the parties measure 224 positions to estimate a common error. For every initial syndrome they return 31 pairs, each with fidelity above 0.50032868 averaged over subsequent readings. In blocks of order x⁻² all but logarithmically many weak pairs are recovered with joint error of order x².

**Requirements for frequent heralding.** With a Clifford decoder at Bob and arbitrary Alice operations, fixed success and fidelity advantages require the expected rank of the queried phase parities to be at least of order x⁻². In every optical protocol, frequent successes above fixed fidelity 1/2 also require expected feedback of order at least log(1/δ) bits. If Alice selects the best of several registers communicating only classically, then at mean budget O(δ⁻²) and frequent success the selected register must itself have generated at least ε/δ² transmissions with uniformly positive probability. Bob can process all quantum signals jointly and attempt lengths may be random. A candidate uses Bob’s syndrome to choose among decodings of the same large quantum register.

**[Finite entanglement amplification in the critical block](capacidad-termica-critica/amplificacion-en-bloques.pdf).** A block of order δ⁻² produces a 90%-fidelity pair with probability at least exp(−Cδ^(−ν)), ν ≈ 0.626801137, accounting for incomplete batches in one run. This logarithmic probability order is optimal for the specified catalog and collective filter. The limit also applies with arbitrary LOCC inside a symmetrized batch after discarding its seed and with only classical communication between attempts. At block length of order δ^(−s), s ≈ 3.67953656, this 66-type construction achieves frequent success. [Amplification sources, verifiers, and precedents](capacidad-termica-critica/fuentes-amplificacion-en-bloques.zip)

**Random collective measurements.** After comparing 5% random parities and measuring half the sites in preset bases, any selected sublinear group of the remaining pairs is exponentially close to maximally mixed at x = u/√n. Measuring 70% permits joint recovery of the remaining 30% of original weak pairs. For at most 0.3n random parities, in a typical code every branch selecting a single physical pair by sitewise readout satisfies F ≤ 1/2 + 10x + Ce^(−cn), including axes chosen after messages. Section 8.5 gives a weight-based proof for a designed code.

**Syndrome-dependent extraction.** On four pairs, after X₁X₂X₃X₄ and Z₁Z₂, choosing the third parity from both signs raises the coefficient of x² in the probability-weighted sum of squared positive advantages from 4/5 to 658/585. This is a 40.6% improvement for that start. All 15 choices were evaluated. Optimizing over logical decisions through six pairs gives tangent coefficient 907/486 at six, and J₆(1/6) = 21986680478390117/377895886469642592 exactly.

**A sufficient bound for the conjecture.** Jₙ(x) maximizes that sum when each laboratory keeps its quantum register and chooses a new logical Pauli from the messages until one pair remains. Section 8.6 gives the exact recursion on its two child distributions. For some fixed u > 0, a uniformly positive lower bound on Jₙ(u/√n) over large dyadic sizes would suffice. Section 8.8 proves Jₙ(x) ≥ c min(1,n^(2/s)x²), s ≈ 3.67953656, removing the 66-type protocol’s separable ancillas by tracking codes. At critical excess this gives cᵤ n^(−(1−2/s)). The 58-type catalog improves s to about 3.66248373. A size-independent guarantee remains open.

**Memory before feedback.** At a public cut before any feedback, if Alice keeps o(δ⁻¹) qubits and only o(δ⁻²) expected transmissions remain, the probability of reaching any fixed fidelity above 1/2 vanishes. Section 9 gives the version allowing prior feedback.

## One perfect pair in an unknown position

One of n uniformly chosen positions contains a perfect Bell pair. The other positions contain independent pairs at the separable threshold, with fidelity 1/2. The score is the heralded pair’s excess 2F−1 weighted by its success probability. The same procedure must have zero mean excess if all pairs are at threshold. [Syndromes, optimal fidelity, and the critical distillation window](capacidad-termica-critica/sindromes-y-ventana.pdf) · [Sources, exact calculations, and Lean checks](capacidad-termica-critica/fuentes-sindromes-y-ventana.zip)

**Effect of feedback.** With messages only from Alice to Bob the exact optimum is 1/n. With three pairs and two-way messages it is possible to reach 10/27 versus 1/3. Compare the first two parities and keep the third pair if the signs differ. For one to six pairs the Pauli optima multiplied by n are 1, 1, 10/9, 32/27, 34/27, and 320/243. The one-way proof uses symmetric extensions and allows arbitrary local operations.

**Sufficient improvement.** The first amplification gives excess at least c n^(−1+1/s*), with s* ≈ 3.67954. With the flow protocol the exponent becomes approximately −0.72587236. Reaching c/√n for every large dyadic n would suffice. At x = u/√n and 0 < u ≤ 1, replacing the real contrast by its first-order term costs at most u² uniformly in n. A related criterion applies directly to the optical channel and any LOCC protocol. The quadratic rate is open.

**Single-branch fidelity.** For raw fidelity (1+x)/2, the minimum Pauli branch size giving 90% fidelity is asymptotic to ln(13)/x. At x = u/√n, the best critical-block conditional error is of order exp(−u√n). Achieving that error has at most exponentially small probability in n for every LOCC protocol. A fixed fidelity above 1/2 with uniform success would suffice. With unlimited input, one reply from Bob selecting the first matching block attains the required feedback order 1/x bits for threshold-saturating successes. It consumes exponentially many pairs in 1/x.

## Bell-error suppression and recovery after parity measurements

**Optical rate.** Depending on the first sign, the parties may split a register and process both parts, or keep two logical pairs together and combine them with another register of the same type. Charging probabilities and uses gives Q₂ ≥ cδˢ with s ≈ 3.66248373. The certificate enumerates 58 types and 371 transitions. In O(δ⁻²) uses the 90%-fidelity success probability is at least exp(−C/δ^ν), ν ≈ 0.624411. This guarantee vanishes toward threshold. [Bell-error suppression and parity recovery](capacidad-termica-critica/recuperacion-y-errores.pdf) · [Recovery sources, certificate, and checks](capacidad-termica-critica/fuentes-recuperacion-y-errores.zip)

**Cost of suppressing two errors.** For independent Bell-diagonal inputs with masses aᵢ ≥ bᵢ ≥ cᵢ ≥ dᵢ > 0 and aᵢ > 1/2, let X be the positive output fidelity excess and q the sum of the two smallest output errors. The maximum of 1+X/q on an LOCC branch is the product of (aᵢ−bᵢ)/(cᵢ+dᵢ). Among branches attaining it, the largest sum of pX is the product of (aᵢ−bᵢ) less the product of (cᵢ+dᵢ). For n isotropic pairs of excess x with nx approaching a positive constant this sum decays as 3⁻ⁿ. Repetition projection attains both optima. [Single-pair precedent](https://doi.org/10.1103/PhysRevA.77.012332)

**Existence and frequency.** For m = ⌊γ√n⌋ random Pauli parities the transition occurs at γ = √2. Below it, with high probability every syndrome admits a branch starting at fidelity 1/2 with positive slope. Above it only the zero syndrome does. For √(2 log₂(5/3)) < γ < √2, every syndrome qualifies but the combined probability of all entangled branches starting exactly at 1/2 is exponentially small in n for every subsequent protocol. Makuta and Augusiak gave the geometric criterion and the minimum-generator result for a designed code. This note treats a random prefix and the probability mass available to the parties. [Geometric precedent](https://arxiv.org/abs/2012.01164)

**Recovering the register.** On the same blocks the parties can forget the signs, identify and correct the Pauli displacement induced by measurement, and recover all but O(√n) pairs with trace error ≤ exp(−c√n). Allowing that small a boundary deficit changes the achievable slope from exponentially small to growing in n. Uniform positive weighted contrast at physical noise x = u/√n would imply the quadratic rate.

## Copy permutations and quantum capacity

**Equivalent formulation.** At each noise margin, use a source with mean local energy one photon. At each copy count a finite matrix is computable by determinants. Each party reads its local labels and keeps the quantum register inside each label. At fixed noise the optimal rate per copy tends to the optical-source rate. The full conjecture is equivalent to constructing codes with yield at least a positive constant times n·4⁻ʲ for every sufficiently small margin u = 2⁻ʲ. [Copy permutations and quantum capacity near the Gaussian threshold](capacidad-termica-critica/permutaciones-y-capacidad.pdf)

**Restricted strategies.** Retaining one Bell direction per sector and isotropically averaging the entire register gives rate per copy o(u²), even after optimizing block length and jointly processing all outputs. Selecting only sectors of positive coherent information also misses quadratic order. For six copies, u = 0.22, and bilateral sector (3,3), the five-dimensional Bell fidelity is 0.2004375 and selection probability 0.0029643.

**Recoverable pairs.** With n of order u⁻², calibrating two levels on n²ᐟ³ copies recovers nearly n weak pairs with vanishing joint error. In four qubits the spin-zero projection amplifies excess by 24/13 with boundary probability 13/81. Isotropic averaging and repetition give exponent 5.24510. The project lower-bound exponent when this note was written was 3.66248. Collective yield uniform in the margin remains open. [Permutation reduction proofs, code, and sources](capacidad-termica-critica/fuentes-permutaciones-y-capacidad.zip)

**[Exact pair dilution and lattice codes for the Gaussian channel](capacidad-termica-critica/dilucion-y-reticulas.pdf).** The full channel reduces to growing-dimensional Bell pairs with independent integer errors obtained by rounding position and momentum noise. At δⱼ = 2⁻ʲ and dⱼ = 2^(12j)+1, distilling at least c·4⁻ʲ pairs per copy for all sufficiently large j is equivalent to the conjecture. [Dilution and lattice sources, verifiers, and precedents](capacidad-termica-critica/fuentes-dilucion-y-reticulas.zip)

**Cost of an optical readout.** A single-mode GKP lattice returning a qubit and its syndrome has maximum relative entropy of entanglement asymptotic to 0.42558940 δ³ per mode. The hexagonal lattice maximizes the coefficient. Page 17 shows the entangled syndrome region and square-lattice comparison. For any fixed mode count and one output qubit the ceiling is o(δ²) uniformly in lattice shape. At least (ln 13 + o(1))/δ modes are necessary for even one 90%-fidelity branch.

**Exact pair conversion.** One isotropic pair with fidelity (1+y)/d produces a product of isotropic pairs with fidelities (1+xᵢ)/dᵢ and dᵢ ≥ d exactly when ∏ᵢ(1+xᵢ) ≤ 1+y. For qubit inputs with product at most 3/2, every two-way branch separately admits a symmetric extension on each side. Joint one-way distillation of independent blocks of this size has zero rate.

**A memory updated with each input.** Repeated Pauli parity comparisons of a retained pair with a raw isotropic pair of fidelity (1+x)/2 satisfy 2F−1 ≤ 3x/(1+2x) on every history. Even using probes prepared by arbitrary LOCC requires at least ln 5 / ln[(1+2x)/(1−x)] inputs in a block to aim at 90% fidelity. Section 17.3 also charges the mass of useful probes. An instrument combining registers to herald a 90%-fidelity pair with uniform success in O(δ⁻²) uses remains open.

## Capacity and distillation memories

Including failures improves the earlier optical lower-bound exponent from 3.66248 to 3.65583. Seventy-five rules start with two pairs and 613 start with four. Exact rational arithmetic reconstructs 4,127 transitions. At O(δ⁻²) uses the exponent in the success guarantee exp(−C/δ^ν) falls to ν ≈ 0.623469. Uniform positive success remains open. [Near-threshold capacity and distillation memories](capacidad-termica-critica/memorias-y-capacidad.pdf) · [Distillation memory sources and certificate](capacidad-termica-critica/fuentes-memorias-y-capacidad.zip)

**Keeping the error distribution.** Globally isotropizing after each fusion gives an optimal fixed-fidelity yield that scales as x^5.64445756… for raw fidelity (1+x)/2. The exact exponent is 1 + ln(9)/ln(130/81) and an eight-level memory per laboratory attains it. For sequential isotropic processing, the threshold of D x for a possible 90%-fidelity branch is 84/13. The note also gives the exact fidelity–probability boundary for compressing one isotropic copy.

**Weak measurements.** After a local half-angle rotation, a weak Pauli measurement on a memory commuting with parity can be simulated by randomizing between zero and full strength. For arbitrary memory, equation (10) gives the exact coherence correction between parity outcomes. If all raw pairs enter by this control, equation (11) gives p(2f−1) ≤ 3x E[Σᵢ sin²θᵢ]. With seven inputs, a two-pair memory retaining the Bell error profile achieves slope 850/729 in the specified experiment. A uniform yield for growing input count remains open.

## Bell-pair flows and the threshold optical signal

**Pairs reaching the output.** Pairs of different fidelities and error types can be combined. Each round replenishes the types later rounds consume. Including losses improves the earlier exponent from 3.6558244 to 3.64793563. At a budget proportional to δ⁻² uses the probability of a 90%-fidelity pair is at least exp(−C δ^(−ν)), ν ≈ 0.622347315. [Bell-pair flows and the threshold optical signal](capacidad-termica-critica/flujos-y-senal-optica.pdf) · [Flow certificates, verifiers, and sources](capacidad-termica-critica/fuentes-flujos-y-senal-optica.zip)

**A sufficient test.** In the energy-one optical model, the threshold slope of Bell excess for a saturating filter is n times the probability πₙ of transferring a hidden differential excitation to the output singlet. The project bound for πₙ is at least c n^(−0.72587236…) and its upper bound is n^(−1/2). A fixed fraction of that ceiling at every sufficiently large dyadic size would suffice.

**Screening before decoding.** Screening copies individually and retaining a vanishing fraction loses Bell advantage in the critical window. Theorem 6 also allows any final code length and output count. Each predefined group of at most C/u² copies may be processed jointly, with classical messages between groups. If groups keeping quantum systems cover only an expected fraction η of all inputs, subsequent yield is at most C′u²√η per input. Achieving quadratic order requires processing sufficient material jointly and accounting for failures.

## Quadratic distillation under separable operations

**A heralded critical-block pair.** For m² inputs of initial fidelity (1+3/m)/2 the separable instrument retains a pair with limiting probability 7.729% and fidelity 90.460%. Two binomial tails give the values. The original optical preparation gave coefficient 0.00012549 on δ². The two-position-packet preparation with the same separable instrument and final distillation certifies a coefficient above 0.000459 per use. Product Kraus operators are supplied for success and failure. [Quadratic separable distillation and the cost of counting](capacidad-termica-critica/instrumento-separable-y-conteo.pdf)

**Announcing the mismatch count.** The flag probability is locally reproducible. If the exact count is read first, every separable instrument with that law throughout the family leaves the same conditional state at every noise level. That state is separable. Reporting only an interval of width w gives weighted excess at most Cxw log(ew), including subsequent collective processing.

**An LOCC target.** It would suffice to approximate the constructed flag and pair on the specified source to trace distance 0.003 for all sufficiently large m. Alternatively one could simulate it in batches with entanglement consumption uniformly below the limiting output of 0.03049 Bell pairs per block. At fixed noise a small initial reserve can be replenished. Both local constructions remain open. [Sources, proofs, and verifiers for separable distillation](capacidad-termica-critica/fuentes-instrumento-y-conteo.zip)

## Local instruments and limits of tested strategies

**Feedback from Bob.** The channel admits k = ⌊1/δ⌋ virtual receivers with identical output marginals. For deterministic protocols of arbitrary length using at most b feedback bits, fidelity to a D-dimensional Bell pair is at most 1/D + (1−1/D) min(1,2ᵇ/k). For a 90%-fidelity qubit pair this requires at least ⌈log₂(0.8k)⌉ bits when positive. At δ = 1/64 this is six bits for the whole block. [Gaussian extendibility, Eq. S63](https://arxiv.org/pdf/1904.02692) · [Compatibility of isotropic states](https://arxiv.org/abs/1305.1342)

**The extra photon.** Receiving two photons in two modes lets Bob keep a one-photon state without learning its occupied mode. The branch probability tends to 16/81 and its Bell excess is asymptotic to 3δ/8. Distilling this branch separately adds at least a positive constant times δ^(19/5) to the previous rate. With the same distiller constant the one- and two-photon branches multiply the certified lower coefficient by 1.22343… in the limit, with the same exponent 3.8.

**One signal photon across many modes.** Including all output sectors gives relative entropy of entanglement as a sum of binary divergences, specializing Barber and Pirandola’s result. For one signal photon uniformly entangled across d modes the rate per use is O(δ²/d), including collective processing of independent outputs. [Theorem K.2](https://arxiv.org/html/2610.26783v2#A11)

**Use budget for a Bell pair.** At δ = 0.05 a protocol with a deterministic use limit needs at least 216 uses to deliver 90% fidelity in half its attempts. Delivering on every attempt requires at least 614. Both necessary conditions compare the energy tails of the two noise laws.

## Parities of mode groups

Positive-energy encoding maintains order one signal photon per mode. Retaining several photons but compressing the complete output to one symmetric fidelity still loses a factor in the number of uses. The note computes the fidelity for any retained count and proves the loss up to B times the mode count for fixed B. Keeping the joint quantum registers permits a less destructive measurement.

For two modes and two signal photons both parties measure only the parity of the first mode’s occupation. When two photons arrive and both results are even, the qubit pair has excess 2F−1 asymptotic to 4δ/7. The joint probability tends to 7/96 per two-use attempt.

**Growing groups.** On each of the four parity outcomes for the symmetric source, sacrificing logarithmically many noisy pairs suffices to recover the rest with joint error bounded by any prescribed power of the margin. This retains the established exponent 19/5. In the typical-sector source, selecting only two occupation words per outcome before feedback limits the rate to O(δ⁴ ln²(1/δ)) on blocks of order 1/δ².

**Remaining mathematical task.** Reading photon differences with auxiliary pairs and then using coherent information gives insufficient net yield in the studied blocks. High-weight parity blocks keep a joint noise signal but have negative direct coherent information on each branch. A sufficient result would obtain by LOCC a pair of fidelity at least 1/2+η in a block of size proportional to 1/x² with success probability bounded below, with η and that probability independent of x.

## Materials and verification

The first collection includes the article, seven capacity notes, LaTeX sources, figures, calculations, prepared submission materials, three interactive explanations, and a SHA-256 manifest. Nine Lean files and seven Python verifiers were rerun. The article’s certificate checks 8,831,680 integer coefficients. The eighth note’s verifier checks 495 spectral blocks, 2,460 pairs of binomial laws, gamma-test minima, and 32 partial readouts. Lean checks four scalar lemmas. The ninth note includes rational verification, an independent check of 1,533 branches, and four Lean algebra lemmas. Worldwide priority for project-specific results has yet to be established.

[Complete research archive from November 29, 2026](base-cuantica-2026-11-29.zip)

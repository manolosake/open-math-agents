# Two-way quantum capacity near the entanglement-breaking threshold

**Manuel Alejandro Ponce Martínez, independent researcher.** This collection asks how many nearly perfect Bell pairs two laboratories can distribute through a noisy optical channel with unlimited two-way classical communication. It includes the photon-sector manuscript that led to the question, the research notes, and the code and certificates behind their partial results. The quadratic lower bound under ordinary local operations and classical communication (LOCC) remains open.

For an introduction in Spanish, start with the account of Alice and Bob. The research index organizes the results by their hypotheses and links each to its proof. The notebook records which approaches have been tried and where they stop. [Desde Alicia y Bob hasta la conjetura](RECORRIDO.md) · [Índice de resultados](INDICE-INVESTIGACION.md) · [Cuaderno de investigación](CUADERNO-DE-INVESTIGACION.md)

## The open problem

Use quadratures with $[Q,P]=i$ and vacuum variance $1/2$. Each use of the single-mode bosonic channel $\mathcal Z_t$ independently displaces both quadratures by independent real Gaussian variables of mean zero and variance $t$. At $t=1$ the channel is entanglement breaking. For $0<\delta<1$ let $Q(\delta)=Q_2(\mathcal Z_{1-\delta})$, the optimal asymptotic rate of nearly perfect Bell pairs per channel use with quantum memories, unrestricted input energy, no initially shared entanglement, and ordinary LOCC. First take the limit of many channel uses at fixed $\delta$. The rate includes discarded attempts.

**Does there exist a constant $c>0$ such that $Q(\delta)\ge c\delta^2$ for every sufficiently small $\delta>0$?**

The upper bound of Pirandola, Laurenza, Ottaviani and Banchi is $[-\delta-\ln(1-\delta)]/\ln 2=\delta^2/(2\ln 2)+O(\delta^3)$. Mele, Lami and Giovannetti established positive two-way capacity on the entire non-entanglement-breaking side. Positivity at each noise level leaves the rate of approach to zero undetermined. Barber and Pirandola compute the capacity for the larger class of operations that completely preserve positive partial transpose (PPT). These results motivate the LOCC question as posed here. [PLOB](https://arxiv.org/abs/1510.08863) · [Mele, Lami and Giovannetti](https://arxiv.org/abs/2303.12867) · [Barber and Pirandola](https://arxiv.org/abs/2610.26783)

## What the research notes establish or test

| Result | Scope and evidence |
| --- | --- |
| Photon correlation thresholds | For the equality proposed in Barber and Pirandola's Appendix O.3, the manuscript gives proofs at the first, second and penultimate thresholds and a reduction to two physical modes. An exact integer certificate covers all thresholds whenever the smaller photon count is at most 64. The remaining range is identified in the manuscript. [English manuscript](umbral-fotonico-lean/manuscrito/thresholds.pdf) · [Scope of the written and formal proofs](umbral-fotonico-lean/manuscrito/LEEME.md) |
| Lower bound with ordinary LOCC | An explicit protocol in the working notes attains $Q(\delta)\ge c_0\delta^{15300551/4194304}$. Its exponent is approximately 3.64794. The rational certificate checks the balances for 412 types, including 85 additional rules for unequal inputs. The proof charges the cost of failed attempts and waiting pairs to the optical inputs. [Proof](capacidad-termica-critica/flujos-y-senal-optica.pdf) · [Certificate](capacidad-termica-critica/certificado-flujo.json) |
| Equivalent finite-dimensional question | For $\delta_j=2^{-j}$ the notes reduce the question to distilling explicit bipartite states $J_{M_j,1-\delta_j}$ with $M_j$ the least odd integer at least $Kj$, for sufficiently large fixed $K$. What remains is a uniform two-way distillation rate of order $4^{-j}$ per copy. For a single instance with $M=31$ and $\delta=1/1024$, a nine-position filter has success probability between 0.03250 and 0.03251 and Bell fidelity between 0.50017 and 0.50018. [Proof and finite example](capacidad-termica-critica/dos-bases-gaussianas.pdf) · [Exact rational verification](capacidad-termica-critica/certificar-nueve-posiciones.py) |
| Gaussian grid extraction | The first negative partial transpose can occur at a much smaller noise margin than single-copy two-qubit extraction. A Poisson filter succeeds with probability bounded below if the local dimension grows at least as $\sqrt{\ln(1/\delta)}$. At sublogarithmic dimension, distilling all pairs produced by this filter still gives rate $o(\delta^2)$. [Proof](capacidad-termica-critica/umbrales-de-la-cuadricula.pdf) · [Sources and interval checks](capacidad-termica-critica/fuentes-umbrales-cuadricula.zip) |
| Three coherent residues | At a fixed positive step, a one-copy Poisson filter keeping three levels is equivalent in rate order to isotropic qubit pairs. A joint filter for two copies improves the weighted Bell slope from 0.00048863 to 0.00112745 in a numerical example. [Proof and numerical comparison](capacidad-termica-critica/residuos-coherentes.pdf) · [Reproduction files](capacidad-termica-critica/fuentes-residuos-coherentes.zip) |
| Collective filters with diagonal localization | For any number of copies of the Gaussian-grid state, one two-qubit output branch per center gives weighted Bell advantage $O(\delta)$. A constant advantage at length $O(\delta^{-2})$ requires exponentially many refined success branches after localization on a set of centers with positive probability. The bound applies to the stated class of one-pair instruments. [Proof](capacidad-termica-critica/ramas-y-filtros-colectivos.pdf) · [Sources and checks](capacidad-termica-critica/fuentes-ramas-y-filtros-colectivos.zip) |
| Separable operations | A separable instrument in the notes attains the quadratic order. Its implementation with the allowed local operations and classical messages is an open step. The notebook also records limitations proved for specific measurements, codes and block sizes. [Separable instrument](capacidad-termica-critica/instrumento-separable-y-conteo.pdf) · [Assumptions for the individual results](INDICE-INVESTIGACION.md) |

The PDFs are working manuscripts. Their mathematical arguments, formalized lemmas and finite computations have different scopes, which the source notes specify. The photon manuscript records the use of OpenAI Codex for candidate arguments, formalization, computation and drafting. Independent assessment of the project’s results and of their priority remains open.

## Reproducing the work

From the root of the extracted collection, these commands run the two exact checks highlighted above. The scripts use the Python standard library. The independent floating-point reconstruction also requires NumPy.

~~~sh
cd capacidad-termica-critica
python3 reacciones-exactas.py
python3 certificar-nueve-posiciones.py
python3 verificar-dos-bases.py
~~~

The photon supplement pins Lean 4.20.0 and Mathlib. With Git, Elan, Lake and Python available, run the following from the root. The second command runs both photon formalizations and the exact Newton-coefficient certificate. Individual capacity notes document their own Lean files, numerical tests and assumptions. [Photon supplement](umbral-fotonico-lean/REPRODUCIBILITY.txt) · [Two-basis note](capacidad-termica-critica/reproducir-dos-bases.txt) · [Flow protocol](capacidad-termica-critica/reproducir-flujos.txt)

~~~sh
cd umbral-fotonico-lean
./verificar.sh --articulo
~~~

This collection accompanies the problem proposed by @manolosake. [Left to Solve proposal #142682](https://github.com/lefttosolve2/open-math-agents/pull/142682)

For the paper figures and early teaching material, see the [photon spectrum](figuras-umbrales), the [interactive explanations](explicaciones) and the [original English manuscript and figure data](umbral-fotonico-lean/manuscrito). Dated ZIP files preserve earlier stages and submission materials. They document versions of the work. The root SHA-256 manifest covers the distributed files, and archive manifests cover their corresponding editions. From the root, run `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux.

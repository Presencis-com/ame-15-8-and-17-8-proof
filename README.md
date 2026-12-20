# Machine-Checked Proofs of Pure AME(15, 8) and AME(17, 8) States (Open Quantum Problem 35)

Complete, self-contained Lean 4 (`leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`) formal proofs of:

- `OpenQuantumProblem35.ame_15_8 : OpenQuantumProblem35.ExistsAME 15 8`
- `OpenQuantumProblem35.ame_17_8 : OpenQuantumProblem35.ExistsAME 17 8`

matching the `OpenQuantumProblem35` definitions in `google-deepmind/formal-conjectures` (`FormalConjectures/OpenQuantumProblems/35.lean`) verbatim.

Both entries appeared open (`?`) in the Huber–Wyderka Table of Absolutely Maximally Entangled States (`https://huberfe.github.io/table.html`) when checked on December 18, 2026, though pure quantum codes `[[15, 0, 8]]_8` and `[[17, 0, 9]]_8` were already recorded in Markus Grassl's Code Tables (`codetables.de`, see Prior Art below). Standard linear Reed–Solomon / MDS code constructions over $\mathbb{F}_q$ yield quantum MDS (`AME(n, q)`) states only up to length $n \le q + 1$ ($= 9$ for $q = 8$), whereas general quantum Singleton and shadow upper bounds (Huber & Grassl, *Quantum* 4 (2020), 284) allow lengths up to $O(q^2)$; both witnesses here are non-MDS symmetric circulant graph states over $\mathbb{F}_8$.

## Prior Art & Attribution

- **`codetables.de` & `mizopl/we-star`:** Markus Grassl's Code Tables (`https://www.codetables.de/`) already record `[[15, 0, 8]]_8` and `[[17, 0, 9]]_8` (the latter updated October 21, 2026 from `@mizopl` / Gajewski's `GF(8)` circulant `[1, 2, 5, 1, 5, 2, 2, 2]` in [`mizopl/we-star`](https://github.com/mizopl/we-star/tree/cc89f072103124a5afe038187ce79ba29e9f921b/solutions/ame-states-open-cells-huber-table)).
- **Algebraic comparison:** Over $\mathbb{F}_8 = \mathbb{F}_2[x]/(x^3 + x + 1)$, our `AME(17, 8)` chord vector `[1, 2, 6, 1, 6, 2, 2, 2]` shares the same 3-class Cayley partition $(S_1, S_2, S_3)$ with $S_1 = \{\pm 1, \pm 4\}$ and $S_2 = \{\pm 3, \pm 5\}$, using $6 = x^4$ on $S_2$ instead of $5 = x^{-1}$. Under $a \mapsto 5 a^2$, $(1, 2, 6) \mapsto (5, 2, 1)$ swaps $S_1$ and $S_2$, but since $(S_1, S_1, S_3)$ has $34$ triangles while $(S_2, S_2, S_3)$ has $102$, no transformation in $S_{17} \times \mathbb{F}_8^\times \times \mathrm{Gal}(\mathbb{F}_8/\mathbb{F}_2)$ maps one circulant adjacency matrix to the other.
- **Formalization contribution:** This repository provides standalone, zero-`sorry`, zero-`native_decide` Lean 4 kernel proofs of both `OpenQuantumProblem35.ExistsAME 15 8` and `OpenQuantumProblem35.ExistsAME 17 8`.
- **Composite-dimension context:** Dr. Palash Pandya (`arXiv:2612.00509`, v1 Nov 30, 2026; v2 submitted Dec 18, 2026) independently uses pure `AME(15, 8)` and `AME(17, 8)` from Grassl's Code Tables alongside coherent couplings to push composite thresholds further (`AME(13, d)` for $d \ge 43$, `AME(15, d)` for $d \ge 211$, `AME(17, d)` for $d \ge 1{,}525$).

## Witnesses

Over $\mathbb{F}_8 = \mathbb{F}_2[x]/(x^3 + x + 1)$ (elements `0..7` encoding $a_0 + a_1 x + a_2 x^2$, trace $\mathrm{Tr}(a) = a_0$):

- **`AME(15, 8)`:** symmetric $C_{15}$ circulant graph state with first row
  `[0, 1, 4, 2, 6, 6, 4, 2, 2, 4, 6, 6, 2, 4, 1]`
  verified across all $\binom{15}{7} = 6{,}435$ seven-party cuts (`429` canonical cyclic orbits).
- **`AME(17, 8)`:** symmetric $C_{17}$ circulant graph state using only `{1, 2, 6}` with first row
  `[0, 1, 2, 6, 1, 6, 2, 2, 2, 2, 2, 2, 6, 1, 6, 2, 1]`
  verified across all $\binom{17}{8} = 24{,}310$ eight-party cuts (`1,430` canonical cyclic orbits).

## Verification Properties

- **Zero `sorry`**
- **Zero `native_decide`** (all 429 + 1,430 left-inverse matrix equations and strict cyclic-orbit minimality checks are reduced purely in the Lean 4 kernel via `decide`)
- **Standard axioms only:** `[propext, Classical.choice, Quot.sound]`

## Build & Verify

```bash
lake build ChallengeAME15And17 SolutionAME15And17
```

## License

Apache-2.0 — Presencis Ltd. (Scott Brown, 2026).

# Machine-Checked Proofs of Pure AME(15, 8) and AME(17, 8) States (Open Quantum Problem 35)

Complete, self-contained Lean 4 (`leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`) formal proofs of:

- `OpenQuantumProblem35.ame_15_8 : OpenQuantumProblem35.ExistsAME 15 8`
- `OpenQuantumProblem35.ame_17_8 : OpenQuantumProblem35.ExistsAME 17 8`

matching the `OpenQuantumProblem35` definitions in `google-deepmind/formal-conjectures` (`FormalConjectures/OpenQuantumProblems/35.lean`) verbatim.

Both states resolve open (`?`) entries in the Huber–Wyderka Table of Absolutely Maximally Entangled States (`https://huberfe.github.io/table.html`), and `AME(17, 8)` surpasses the $N \le 2q = 16$ threshold for the even prime power $q = 8$.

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

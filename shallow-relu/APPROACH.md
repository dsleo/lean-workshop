# Approach

Paper: L. Dana, L. Pillaud-Vivien, F. Bach, *Convergence of Shallow ReLU Networks on Weakly Interacting
Data*, NeurIPS 2025 (arXiv:2502.16977v2).

## What others do

| Work | What we take from it |
|---|---|
| [HumanLean](https://humanlean.ai/) (project page; the preprint link returned 404 on 2026-12-31) | Mirror the paper's own argument, prove internal results, expose external results explicitly, keep custom definitions few, report flaws of the source instead of hiding them. |
| [Paper2Lean](https://arxiv.org/abs/2611.26272) | Formalize statements first, freeze them, then prove. Compilation is not fidelity: experts found 21 of 494 compiled items unfaithful. |
| [Verifying and Strengthening NTK Theory](https://arxiv.org/abs/2611.27487) | The nearest result: gradient flow of a two-layer net in Lean, for tanh in the lazy regime. Its lesson is to prove that the flow exists. It does not cover ReLU or this regime. |
| [HighDimProb](https://github.com/dududuguo/HighDimProb) | Has Bernstein and random matrices, but is pinned to Lean 4.29. Not used: the two tail bounds needed here are short. |
| Our [large-stepsizes](../large-stepsizes) project | `Defs` and `Statements` apart from proofs, checksums, `DEVIATIONS.md`, no `sorry`, standard axioms only. |

We found no earlier formalization of this paper, nor of gradient flow for ReLU networks.

## Decisions

1. **Libraries.** Mathlib and TauCeti at the commit used by `large-stepsizes`. They already have absolutely
   continuous functions with the fundamental theorem of calculus, the multivariate central limit theorem,
   the delta method and covers of the sphere. No external theorem is assumed.
2. **The flow is a differential inclusion.** ReLU has no derivative at 0. With the paper's choice
   `σ'(0) = 0` the equation can have no solution: with correlated data a neuron can be pushed back to 0
   from both sides. So a trajectory is absolutely continuous and solves the equation at almost every time,
   with *some* value of `σ'(0)` in `[0, 1]`. The theorems hold for every such trajectory, the paper's
   included, and existence is a separate theorem, so they are not vacuous.
3. **"Deactivated neurons do not reactivate alone"** is a hypothesis (`NoReactivation`) where the paper
   uses it: orthogonal data and the collapse example.
4. **Probability.** "With probability at least `1 - ε`" is: the set of bad initializations has measure at
   most `ε`. Constants are quantified before everything they must not depend on.
5. **Printed claims that fail** are repaired as little as possible, listed in `DEVIATIONS.md`, and refuted in
   Lean when that is short.
6. **Order of work.** Definitions, statements, checksums; then calculus of the flow, Theorem 1, the
   probability lemmas, orthogonal data, phase transition, collapse, existence; then an axiom audit.

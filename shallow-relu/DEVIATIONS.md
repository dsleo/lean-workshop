# Departures from the printed paper

Paper: Dana, Pillaud-Vivien, Bach, *Convergence of Shallow ReLU Networks on Weakly Interacting Data*,
NeurIPS 2025 (arXiv:2502.16977v2). The statements are in
[ShallowRelu/Statements.lean](ShallowRelu/Statements.lean), the definitions in
[ShallowRelu/Defs.lean](ShallowRelu/Defs.lean).

## Status

Every numbered lemma, theorem, proposition and corollary has a Lean statement and a proof, without `sorry`
and with only Lean's three standard axioms. Several statements are **repaired versions** of the printed
ones: see D1 to D9. Conjecture 1 is
refuted in the reading given in D10, and proved for balanced labels and orthonormal inputs (D11). The numerical experiments are out of scope.

| Paper | Lean theorem | File |
|---|---|---|
| The flow exists (used, not stated, in Section 2) | `existsGradientFlow`, `existsFlowNoReactivation` | `Existence.lean` |
| Lemmas 1 and 2 | `lemma1`, `lemma2` | `Curvature.lean` |
| Theorem 1 | `theorem1` | `Convergence.lean`, `Init.lean` |
| Lemma 3 (repaired), Corollary 1 | `lemma3`, `corollary1` | `Data.lean` |
| Lemma 4 | `lemma4` | `Clt.lean` |
| Lemma 5 (second part repaired), Lemma 6 (repaired) | `lemma5`, `lemma6` | `Init.lean` |
| Lemma 7 (upper bound repaired) | `lemma7` | `Curvature.lean` |
| Lemma 8, Proposition 1 (repaired) | `lemma8`, `proposition1` | `Extinction.lean`, `Typical.lean` |
| Proposition 2 | `proposition2` | `Riccati.lean`, `Groups.lean`, `Rates.lean` |
| Theorem 2 (repaired) | `theorem2` | `Phase.lean` |
| Proposition 3 | `proposition3` | `Collapse.lean` |
| Conjecture 1 (refuted) | `not_conjecture1` | `Conjecture.lean` |
| Conjecture 1 for balanced labels (added assumptions) | `balancedConjecture1` | `ClassFlow.lean`, `Growth.lean`, `Together.lean`, `ClassRate.lean`, `Handover.lean`, `Masses.lean`, `Halves.lean`, `BalancedFlow.lean`, `BalancedInit.lean`, `Balanced.lean` |

Three printed claims are refuted in `Refuted.lean`: `not_lemma3Printed`, `not_lemma5NecessityPrinted`,
`not_lemma7UpperPrinted`. The other reasons given below are pen-and-paper arguments.

`Sanity.lean` checks that the hypotheses on the initialization can be met in every dimension
(`exists_isInitLaw`) and that `velocity` is `-p ∇L` wherever no neuron sits at a kink
(`velocity_eq_neg_gradient`). That some data satisfy `IsDataLaw` and `GroupInit` is not proved.

## The statements changed after they were frozen

`Defs.lean` and `Statements.lean` were checksummed before any proof. `Defs.lean` has not changed.
`Statements.lean` (first checksum `044a951f…1383d`) was amended twice while proving:

1. `extinctionDim` (Lemma 8, Proposition 1): `(n + log(2p/ε))` became `(n + (log(1/ε)/p)²)`. The first
   version was our own guess and was too weak for few neurons.
2. `Proposition2` is about the curvature with the paper's slope `σ'(0) = 0`, not with the slopes of the
   trajectory. At single times the latter may take any value at a kink, which could break the upper bound.

`Conjecture1` and `BalancedConjecture1` were added afterwards. The other statements did not change then.

`FROZEN.sha256` holds the checksums of the final files.

## Changes of content

**[D1] Lemma 3 and Corollary 1: the law of the inputs.** The paper asks for compact support, mean zero and
covariance (λ/d) I, and says that √d x/‖x‖ is then sub-Gaussian because its norm is constant. The constant can grow
with d, and the claim fails: if x is uniform on {±e₁, …, ±e_d}, two inputs coincide with
probability about 1/(2d), which no bound logarithmic in 1/ε can match. `not_lemma3Printed` proves it. We
assume instead that √d x is sub-Gaussian, with a constant that does not depend on d. The covariance is then
not needed.

**[D2] Lemma 5, second part.** For p ≤ 3 log(n/ε) − 2 the paper says that the event 𝓘 has probability at
most 1 − ε, for any non-zero inputs. With equal inputs this fails (`not_lemma5NecessityPrinted`: n = p = 3,
ε = 1/2, probability 37/64). We assume orthogonal inputs, ε ≤ 1/2 and p ≤ log(n/ε)/log 2 − 1. The order
log(n/ε) is unchanged, the constant is smaller. The first part is as printed.

**[D3] Lemma 6: union bound.** The proof bounds the network at one example, but the loss involves all
of them. We replace log(2/ε) by log(2n/ε). Theorem 1 already has log(4n/ε), so it is not affected.

**[D4] Lemma 7: upper bound.** The printed bound has (C_x⁺)² where correlated inputs can give more. Two equal
inputs and one neuron give μ = 4 and a bound of 2 (`not_lemma7UpperPrinted`). We add ‖XᵀX − D_X‖, which is 0
for orthogonal inputs, the only case in which the paper uses the upper bound. The lower bound is as printed.

**[D5] Lemma 8: dimension and time.** The paper asks for d ≥ κ log(p) log(np) log(1/ε)². During the extinction
phase the output weights grow at a rate of order 1/√n, not 1/n, so √n max⟨wⱼ, xᵢ⟩₊ must be small. This needs
d ≥ κ (n + (log(1/ε)/p)²) log(2p/ε) log(2np/ε). Orthogonal inputs have d ≥ n anyway, so the loss is a product
of logarithms. The time is 2n/(C_y⁻ (C_x⁻)² √Δ) · max⟨wⱼ, xᵢ⟩₊, where the paper has C_x⁻ Δ. The third
hypothesis of the paper (every example has a good neuron) is not needed.

**[D6] Proposition 1.** Same dimension as D5. The term C/n becomes (C/n)(1 + log(1/ε)/p), because the mean of
aⱼ² + ‖wⱼ‖² has a fluctuation of this size. For p ≥ log(1/ε) this is the printed bound. The hypothesis printed
as |aⱼ| − ‖wⱼ‖² > Δ is read as aⱼ² − ‖wⱼ‖² ≥ Δ, as in Lemma 8.

**[D7] Proposition 2.** The norm that enters is ‖w‖₊ = (∑ᵢ⟨w, xᵢ⟩₊²)^{1/2}, not ‖w‖, both in the initialization
|aⱼ| = ‖wⱼ‖₊ and in K₁. We assume ‖wⱼ(0)‖₊² ≤ C_y⁻ n^α, which the lower bound needs: otherwise aⱼ² starts above
its limit. The bounds hold from t = (n^α / C_y⁻) log(C_y⁺ n^α), an explicit time of smaller or equal order than the
printed one. K₁ and K₂ are the printed constants.

**[D8] Theorem 2.** (a) p transitions separate up to p + 1 plateaus, not p. (b) t(ε) is the time at which a
fraction ε of the loss of the group is left, so it decreases in ε and the width is t(ε) − t(1 − ε), the opposite of
the printed sign. (c) The width is (2/‖Dⱼ^∞‖) log C(ε)/log n, with
C(ε) = (ε^{-1/2} − 1)/((1 − ε)^{-1/2} − 1), which does not depend on the initialization. The paper has 1/(2‖Dⱼ^∞‖).
(d) C(ε) > 1 holds for ε < 1/2 only. The number of groups is fixed and their size grows; the norms ‖wⱼ(0)‖₊ stay
in a fixed interval [m, M].

**[D9] Proposition 3.** The bounds "δ small, y₁ large" are chosen after wⱼ(0) and λ, with λ < min/max strictly. The
printed lower bound on λ is then part of "y₁ large". The conclusion is explicit: L ≥ y₂²/4 from some time on.

**[D10] Conjecture 1.** `not_conjecture1` proves the negation of `Conjecture1`.
- *Reading.* The paper lets C₁, C₂ depend "only on the data and the initialization". If C₂ could change with each data
  set, and so with n, the formula C₂/√n would say nothing about the order in n. `Conjecture1` therefore lets the constants
  depend on ε, the bounds C_{x,y}^{±}, the gap Δ and K only. It keeps the lower bound of ⟨μ_∞⟩ = C₂/√n alone, and it
  grants the gap and the large dimension of Proposition 1, so refuting it also refutes the stronger
  versions, such as an equality or a claim without these hypotheses.
- *Counterexample.* Orthonormal inputs, one label 1, all others −1. After the extinction phase, the neurons active on
  the lone example are active on no other. Their weights are controlled by the output on this example, so its residual
  decays at a rate of order 1/n, and the average curvature is eventually O(1/n).

**[D11] Conjecture 1 for balanced labels.** `balancedConjecture1` proves `BalancedConjecture1`, our own repair of the
conjecture. It is not a statement of the paper.
- *Added assumptions.* Each example shares its label sign with at least βn examples (one class may be empty),
  ‖xᵢ‖ = 1, n ≥ n₀, and the gap Δ and dimension of Proposition 1.
- *Conclusion.* The loss tends to 0 and c/√n ≤ ⟨μ(t)⟩ ≤ C/√n from some time on. c and C depend only on β and C_y^{±};
  C₁ and n₀ also depend on Δ, K and ε. That ⟨μ(t)⟩ has a limit, or that √n ⟨μ_∞⟩ is one constant, is not proved.
- *Still open.* Inputs of different norms: the examples are then fitted at different times and this proof does not apply.
  Classes of a size between 1 and a fraction of n. Independent random signs are balanced with high probability for large
  n, but this step is not in Lean.

## Choices of encoding

- **Gradient flow.** ReLU has no derivative at 0. With σ'(0) = 0 the equation can have no solution, for a neuron can
  be pushed back to a kink from both sides. A trajectory is an absolutely continuous curve that solves the equation at
  almost every time with some value of σ'(0) in [0, 1]. The theorems hold for all such trajectories.
- **Reactivation.** For orthogonal inputs the paper takes deactivated neurons to stay so. This is the hypothesis
  `NoReactivation` of Lemma 8, Propositions 1 to 3 and Theorem 2. Such a flow exists for orthogonal inputs.
- **Probability.** "With probability at least 1 − ε": the set of bad outcomes has (outer) measure at most ε.
- **Initialization.** The law of a neuron (a, w) is symmetric in a, invariant under rotations of w, has no mass at a = 0
  or w = 0, and satisfies E exp((a² + ‖w‖²)/K²) ≤ 2. The paper asks for rotation-invariant marginals; its proofs use
  the joint law.
- **Constants.** C_{a,w} = K²/2 in Theorem 1. In Lemma 6 the ψ₁ norm is replaced by its bound in terms of K².
- **Limit of the average curvature.** ⟨μ_∞⟩ ≥ C/n is stated without assuming that the limit exists: for each c < C/n
  the average is at least c from some time on. The curvature is only considered where the loss is not 0.
- **Assumption 1.** The paper's proof uses |aⱼ|² − ‖wⱼ‖² > 0, the assumption gives ≥ 0. The proof below covers ≥ 0.
- **Lemma 4.** β₀ and γ₀ depend on the data and the law of one neuron. The case γ₀ = 0 is not excluded.

## Where the proofs differ from the paper's

- **Existence** (not in the paper): the slope is smoothed, the smooth equations have global solutions, and a
  subsequence converges by Arzelà–Ascoli. For orthogonal inputs neurons are switched off one after another.
- **Theorem 1.** The paper shows that the largest correctly signed neuron of each example stays positive. This alone
  does not bound μ away from 0, so we show that some correctly signed neuron keeps an activation of order (1 + t)^{-1/2}. The integral of this rate diverges, so the loss tends to 0.
- **Lemma 3.** A 1/4-net of the sphere and an exponential moment for the quadratic form of XᵀX − D_X, instead of a cited
  theorem on random matrices.
- **Lemma 4.** The normalization by ‖R‖², which the paper drops, is kept: n μ(0) is a smooth function of a mean of
  independent vectors, and the delta method applies.
- **Lemma 8.** The dimension enters through the tail of ⟨w/‖w‖, x⟩, proved by averaging over sign vectors.
- **Proposition 2 and Theorem 2.** aⱼ ± (activation of the group) solves a Riccati system with an explicit solution; both
  results are read off from it.

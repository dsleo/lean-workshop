# Departures from the printed paper

Paper: Wu, Marion, Bartlett, *Large Stepsizes Accelerate Gradient Descent for Regularized Logistic
Regression*, NeurIPS 2025 (arXiv:2506.02336v2). The statements are in
[LargeStepsizes/Statements.lean](LargeStepsizes/Statements.lean); `FROZEN.sha256` holds the checksums of
that file and of `Defs.lean`, taken before any proof was written.

## Status

Every statement is proved, without `sorry` and with only Lean's three standard axioms. This includes
Proposition 6 itself: `proposition6` has no external hypothesis. The paper's own route, from the
theorem of Srebro et al., is kept as `proposition6OfSrebro`; that external theorem is not proved here.

| Paper | Lean theorem | File |
|---|---|---|
| Unique minimizer, Lemma 1 | `existsUniqueMinimizer`, `lemma1` | `EoS.lean` |
| Theorem 1 | `theorem1` | `SmallReg.lean` |
| Corollaries 2 and 5 | `corollary2`, `corollary5` | `Complexity.lean` |
| Theorem 3 (repaired) | `theorem3`, `theorem3SmallError` | `Lower.lean` |
| Theorem 4 | `theorem4` | `Upper.lean` |
| Proposition 6 | `proposition6` | `FastRate.lean`, `PACBayes.lean` |
| Proposition 6, from Srebro et al. | `proposition6OfSrebro` | `Population.lean` |
| Theorem 7 | `theorem7` | `Critical.lean`, `NullPreimage.lean` |
| Theorem 8 | `theorem8` | `OneDim.lean` |

The reasons given for D1, D2 and D5 are pen-and-paper arguments: the printed forms are not
formally refuted.

## Changes of content

**[D1] Corollaries 2 and 5: range of ε.** The paper says the error is at most ε "for t ≤ …".
As ε → 1 the bound tends to 0, so it cannot hold for all later t: the loss may rise in the first steps.
For ε > 1 the bound is negative. We state "some t in the range" for ε < 1, and "every later t" for
ε ≤ 1/2.

**[D2] Theorem 3: the numerator.** The paper claims t ≥ ln(1/ε) / (C₃ λ ln²(1/λ)) for all
ε < C₂ λ ln²(1/λ). Write a = λ ln²(1/λ). By the paper's own Lemma 18, GD reaches error a within O(1/a)
steps, while the claim at ε = a requires about ln(1/λ)/a steps. We replace ln(1/ε) by 1 + ln(C₂ a/ε),
which is what the paper's proof supports. `Theorem3SmallError` keeps the printed form for ε ≤ λ².

**[D3] Proposition 6: the external theorem** (only for `Proposition6OfSrebro`). The paper cites Theorem 1 of Srebro, Sridharan and Tewari
(arXiv:1009.3896). We state it as the hypothesis `SrebroSridharanTewari`, specialized to linear
predictors on the unit ball, for n ≥ 2. The source asks for the loss to be bounded for every
prediction, which the logistic loss is not; we ask for it only on the predictions the class can
make, [-B, B], as the paper does implicitly. So the hypothesis is slightly stronger than the published
theorem. The conditional claim is `Proposition6OfSrebro`.

**[D4] Proposition 6: order of quantifiers.** The paper says "for every ŵ, with probability at
least 1 - δ". It then applies the bound to a ŵ computed from the sample, which needs the stronger "with
probability at least 1 - δ, for every w". We state the stronger form, for n ≥ 2 and δ < 1. We also
assume the Hilbert space is separable, to avoid measurability problems.

**[D5] Theorem 8: range of ε.** The number of steps is negative for very large ε. We assume ε ≤ 1.

## Choices of encoding

- `min L̃` is `L̃(wMin)` for a minimizer `wMin`; `ExistsUniqueMinimizer` says there is exactly one.
- Steps are natural numbers and τ is real, so "at step τ" means "at every integer t ≥ τ".
- "Decreases monotonically" means nonincreasing.
- Constants called universal in the paper are quantified before the space, the data, λ and η.
- Corollaries 2 and 5 hold for the C₁ of *any* valid instance of Theorems 1 and 4. Their new constant is
  called C₄ in both; the paper calls it C₃ in Corollary 5.
- The closing remark of Corollary 2 (the case λ ≲ γ²/n²) is not stated separately: there the maximum
  equals 1/(γ√λ).
- Assumption 3 is written with equality of spans. This is the same as equality of ranks, because one
  span contains the other. The dual solution may not be unique; we ask that *some* solution works.
- In Theorem 7, one radius r works for all small stepsizes, as in the paper, and one ε works for all
  large stepsizes, which the paper leaves open.

## Where the proofs differ from the paper's

**Two steps of the paper that do not hold as written** (the results do):

- *Theorem 7, null sets.* The paper says the zeros of a nonzero analytic function on R^d have no
  accumulation point. This is false for d ≥ 2 (take a coordinate function). We use analyticity along the
  lines parallel to a separating direction, then Fubini. Like the paper, we first project GD onto the span
  of the data.
- *Theorem 3, stepsize bound.* The paper gets η ≤ 20 from -x₂ᵀw₁ = (γ² + 0.2)η/2. For this dataset
  ∇L(0) = -(γ, 0.2)/2, not -(γ, 0.4)/2, and -x₂ᵀw₁ = (0.1 - γ²)η/2. We use η ≤ 40, which changes only constants.

**Proposition 6 without the external theorem.** The paper applies Theorem 1 of Srebro et al. (local
Rademacher complexity) on balls of growing radius. Proposition 6 allows a constant factor in front of the
empirical risk, so a PAC-Bayes argument suffices:

1. For σ(z) = 1/(1 + eᶻ) and any shift a, with probability 1 - δ, for all w,
   E σ(y xᵀw + a) ≤ 24 Ê σ(y xᵀw + a) + (4‖w‖² + 8 ln(1/δ))/n (`measure_bad_le`). The prior is
   N(0, I) and the posteriors are N(w, I), on finite-dimensional subspaces that exhaust the space.
2. The logistic loss is at most 4σ plus a weighted sum of σ at the scales 2^j, which controls its
   linear part. Step 1 is used twice, with a = 0 and a = 2 ln n.

The constant is C = 2000. The argument only needs ln²n where the statement has ln³n. It uses the
change of measure for PAC-Bayes and the Gaussian relative entropy from TauCeti.

**Shorter routes:**

- The norm bound on the iterates is an induction using ηλ ≤ 1; it needs no geometric sums.
- Theorem 3 uses a recursion on the optimality gap instead of the paper's Lemma 18.
- Theorem 7 uses the KKT conditions for a lower bound on the curvature at the minimizer, instead of
  asymptotic expansions of the minimizer and of the Lambert W function.
- Theorem 8 uses the first-order condition at the minimizer instead of its asymptotic expansion.

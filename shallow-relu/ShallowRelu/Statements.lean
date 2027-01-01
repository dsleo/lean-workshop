import ShallowRelu.Defs

/-!
# Statements

The results of the paper, as propositions. Numbers are those of arXiv:2502.16977v2. `DEVIATIONS.md` lists
where a statement departs from the printed one.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped InnerProductSpace

namespace ShallowRelu

/-- A gradient flow exists from every initialization. -/
def ExistsGradientFlow : Prop :=
  ∀ (n p d : ℕ) (x : Fin n → Vec d) (y : Fin n → ℝ) (θ₀ : Params p d), 0 < p →
    ∃ θ s, IsGradientFlow x y θ s ∧ θ 0 = θ₀

/-- For orthogonal inputs, some gradient flow never reactivates a neuron. -/
def ExistsFlowNoReactivation : Prop :=
  ∀ (n p d : ℕ) (x : Fin n → Vec d) (y : Fin n → ℝ) (θ₀ : Params p d), 0 < p →
    OrthogonalInputs x → ∃ θ s, IsGradientFlow x y θ s ∧ NoReactivation x θ ∧ θ 0 = θ₀

/-- **Lemma 1** (weight invariance). -/
def Lemma1 : Prop :=
  ∀ (n p d : ℕ) (x : Fin n → Vec d) (y : Fin n → ℝ) (θ : ℝ → Params p d) (s : ℝ → Fin p → Fin n → ℝ),
    IsGradientFlow x y θ s → ∀ j t, 0 ≤ t →
      (θ t j).1 ^ 2 - ‖(θ t j).2‖ ^ 2 = (θ 0 j).1 ^ 2 - ‖(θ 0 j).2‖ ^ 2 ∧
      (‖(θ 0 j).2‖ ≤ |(θ 0 j).1| →
        SignType.sign (θ t j).1 = SignType.sign (θ 0 j).1 ∧ ‖(θ t j).2‖ ≤ |(θ t j).1|)

/-- **Lemma 2** (average-PL curvature). The curvature is `-L'/L` along the flow, and the loss is
`L(0) exp(-⟨μ(t)⟩ t)`. -/
def Lemma2 : Prop :=
  ∀ (n p d : ℕ) (x : Fin n → Vec d) (y : Fin n → ℝ) (θ : ℝ → Params p d) (s : ℝ → Fin p → Fin n → ℝ),
    0 < p → IsGradientFlow x y θ s → loss x y (θ 0) ≠ 0 →
      (∀ᵐ t, 0 < t → HasDerivAt (fun τ ↦ loss x y (θ τ))
        (-(curvature x y (θ t) (s t) * loss x y (θ t))) t) ∧
      ∀ t, 0 ≤ t → loss x y (θ t) = loss x y (θ 0) * Real.exp (-(averageCurvature x y θ s t * t))

/-- **Theorem 1** (global convergence for weakly correlated inputs), with `C_{a,w} = K²/2`. -/
def Theorem1 : Prop :=
  ∀ (n p d : ℕ) (ν : Measure (ℝ × Vec d)) (K : ℝ), IsInitLaw ν K → Asymmetric ν →
    ∀ (x : Fin n → Vec d) (y : Fin n → ℝ) (cx Cx cy Cy ε : ℝ), 0 < n → 0 < ε →
      DataBounds x y cx Cx cy Cy → LowCorrelation x cx cy Cy →
      4 * Real.log (4 * n / ε) * (1 + (K ^ 2 / 2 * (Cx / Cy)) ^ 2) ≤ p →
      initMeasure p ν {θ₀ | ¬ ConvergesAtRate x y (6 / 5 * (cx ^ 2 / Cx) * cy) θ₀} ≤ ENNReal.ofReal ε

/-- The law of one example `(x, y)`: bounded, bounded away from `0`, and `√d x` is sub-Gaussian with a
parameter `Kd` that does not depend on `d`. -/
structure IsDataLaw {d : ℕ} (μ : Measure (Vec d × ℝ)) (cx Cx cy Cy Kd : ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  norm_fst : ∀ᵐ q ∂μ, cx ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ Cx
  abs_snd : ∀ᵐ q ∂μ, cy ≤ |q.2| ∧ |q.2| ≤ Cy
  subgaussian (v : Vec d) : ∫ q, Real.exp ⟪v, q.1⟫_ℝ ∂μ ≤ Real.exp (Kd ^ 2 * ‖v‖ ^ 2 / (2 * d))

/-- **Lemma 3** (repaired: sub-Gaussian inputs). Assumption 2 holds with high probability as soon as
`d ≥ C (n² + n log(1/ε))`. -/
def Lemma3 : Prop :=
  ∀ cx Cx cy Cy Kd : ℝ, 0 < cx → 0 < cy → cx ≤ Cx → cy ≤ Cy → 0 < Kd → ∃ C > 0,
    ∀ (n d : ℕ) (μ : Measure (Vec d × ℝ)) (ε : ℝ), 0 < n → 0 < ε → ε ≤ 1 →
      IsDataLaw μ cx Cx cy Cy Kd → C * (n ^ 2 + n * Real.log (1 / ε)) ≤ d →
      (Measure.pi fun _ : Fin n ↦ μ) {D | ¬ LowCorrelation (fun i ↦ (D i).1) cx cy Cy} ≤
        ENNReal.ofReal ε

/-- **Corollary 1** (convergence in high dimension). -/
def Corollary1 : Prop :=
  ∀ cx Cx cy Cy Kd : ℝ, 0 < cx → 0 < cy → cx ≤ Cx → cy ≤ Cy → 0 < Kd → ∃ C > 0,
    ∀ (n p d : ℕ) (μ : Measure (Vec d × ℝ)) (ν : Measure (ℝ × Vec d)) (K ε : ℝ),
      0 < n → 0 < ε → ε ≤ 1 → IsDataLaw μ cx Cx cy Cy Kd → IsInitLaw ν K → Asymmetric ν →
      4 * Real.log (6 * n / ε) * (1 + (K ^ 2 / 2 * (Cx / Cy)) ^ 2) ≤ p →
      C * (n ^ 2 + n * Real.log (1 / ε)) ≤ d →
      ((Measure.pi fun _ : Fin n ↦ μ).prod (initMeasure p ν))
        {ω | ¬ ConvergesAtRate (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2)
          (6 / 5 * (cx ^ 2 / Cx) * cy) ω.2} ≤ ENNReal.ofReal ε

/-- **Lemma 5** (repaired constant and orthogonal inputs in the second part). About `log(n/ε)` neurons
are enough, and needed, for the event `𝓘`. -/
def Lemma5 : Prop :=
  ∀ (n p d : ℕ) (ν : Measure (ℝ × Vec d)) (K : ℝ), IsInitLaw ν K →
    ∀ (x : Fin n → Vec d) (y : Fin n → ℝ) (ε : ℝ), 0 < n → 0 < ε → (∀ i, x i ≠ 0) → (∀ i, y i ≠ 0) →
      (4 * Real.log (n / ε) ≤ p →
        initMeasure p ν {θ | ¬ WellInitialized x y θ} ≤ ENNReal.ofReal ε) ∧
      (OrthogonalInputs x → ε ≤ 1 / 2 → p ≤ Real.log (n / ε) / Real.log 2 - 1 →
        initMeasure p ν {θ | WellInitialized x y θ} ≤ ENNReal.ofReal (1 - ε))

/-- **Lemma 6** (with a union bound over the examples). The loss at initialization is at most
`2 (C_y⁺)²`. -/
def Lemma6 : Prop :=
  ∀ (n p d : ℕ) (ν : Measure (ℝ × Vec d)) (K : ℝ), IsInitLaw ν K →
    ∀ (x : Fin n → Vec d) (y : Fin n → ℝ) (Cx Cy ε : ℝ), 0 < n → 0 < ε → 0 < Cx → 0 < Cy →
      (∀ i, ‖x i‖ ≤ Cx) → (∀ i, |y i| ≤ Cy) →
      Real.log (2 * n / ε) * max ((K ^ 2 * (Cx / Cy)) ^ 2) (K ^ 2 * (Cx / Cy)) ≤ p →
      initMeasure p ν {θ | ¬ loss x y θ ≤ 2 * Cy ^ 2} ≤ ENNReal.ofReal ε

/-- **Lemma 7** (repaired upper bound: `‖XᵀX - D_X‖` is added). Bounds on the curvature at any
parameters; with the paper's slopes `s² = 1_{j,i}`. -/
def Lemma7 : Prop :=
  ∀ (n p d : ℕ) (x : Fin n → Vec d) (y : Fin n → ℝ) (θ : Params p d) (s : Fin p → Fin n → ℝ)
    (cx Cx : ℝ), 0 ≤ cx → (∀ i, cx ≤ ‖x i‖ ∧ ‖x i‖ ≤ Cx) → IsReluSlope x θ s → loss x y θ ≠ 0 →
      curvature x y θ s ≤ 2 / n * (Cx ^ 2 + interaction x) *
        ⨆ i, (1 / p) * ∑ j, ((θ j).1 ^ 2 + ‖(θ j).2‖ ^ 2) * s j i ^ 2 ∧
      2 / n * (cx ^ 2 - interaction x) * ⨅ i, (1 / p) * ∑ j, (θ j).1 ^ 2 * s j i ^ 2 ≤
        curvature x y θ s

/-- The dimension needed by Lemma 8 and Proposition 1:
`(n + (log(1/ε)/p)²) log(2p/ε) log(2np/ε)`. -/
noncomputable def extinctionDim (n p : ℕ) (ε : ℝ) : ℝ :=
  (n + (Real.log (1 / ε) / p) ^ 2) * Real.log (2 * p / ε) * Real.log (2 * n * p / ε)

/-- **Lemma 8** (extinction in finite time; repaired dimension and time). For orthogonal inputs, at time
`tₙ` the correctly initialized neurons have grown and the others are inactive. -/
def Lemma8 : Prop :=
  ∀ cx Cx cy Cy Δ K : ℝ, 0 < cx → 0 < cy → cx ≤ Cx → cy ≤ Cy → 0 < Δ → 0 < K → ∃ κ > 0,
    ∀ (n p d : ℕ) (ν : Measure (ℝ × Vec d)) (x : Fin n → Vec d) (y : Fin n → ℝ) (ε : ℝ),
      0 < n → 0 < p → 0 < ε → ε ≤ 1 → IsInitLaw ν K → (∀ᵐ q ∂ν, Δ ≤ q.1 ^ 2 - ‖q.2‖ ^ 2) →
      DataBounds x y cx Cx cy Cy → OrthogonalInputs x → κ * extinctionDim n p ε ≤ d →
      initMeasure p ν {θ₀ | ¬ ∀ θ s, IsGradientFlow x y θ s → NoReactivation x θ → θ 0 = θ₀ →
        ∀ j i, let T := 2 * n / (cy * cx ^ 2 * √Δ) * maxActivation x θ₀
          (0 < (θ₀ j).1 * y i → relu ⟪(θ₀ j).2, x i⟫_ℝ ≤ relu ⟪(θ T j).2, x i⟫_ℝ) ∧
          ((θ₀ j).1 * y i < 0 → ⟪(θ T j).2, x i⟫_ℝ ≤ 0)} ≤ ENNReal.ofReal ε

/-- **Proposition 1** (upper bound on the curvature for orthogonal inputs; repaired dimension, and a term
`log(1/ε)/p`). -/
def Proposition1 : Prop :=
  ∀ cx Cx cy Cy Δ K : ℝ, 0 < cx → 0 < cy → cx ≤ Cx → cy ≤ Cy → 0 < Δ → 0 < K → ∃ C > 0,
    ∀ (n p d : ℕ) (ν : Measure (ℝ × Vec d)) (x : Fin n → Vec d) (y : Fin n → ℝ) (ε : ℝ),
      0 < n → 0 < p → 0 < ε → ε ≤ 1 → IsInitLaw ν K → (∀ᵐ q ∂ν, Δ ≤ q.1 ^ 2 - ‖q.2‖ ^ 2) →
      DataBounds x y cx Cx cy Cy → OrthogonalInputs x → C * extinctionDim n p ε ≤ d →
      initMeasure p ν {θ₀ | ¬ ∀ θ s, IsGradientFlow x y θ s → NoReactivation x θ → θ 0 = θ₀ →
        ∀ t, C * n ≤ t → loss x y (θ t) ≠ 0 →
          curvature x y (θ t) (s t) ≤ C * √(p / n) * (⨆ i, |1 - residual x y (θ t) i / y i|) +
            C / n * (1 + Real.log (1 / ε) / p)} ≤ ENNReal.ofReal ε

/-- **Proposition 2** (every order between `1/n` and `1/√n` is reached; the
curvature is the one of the paper, with `σ'(0) = 0`). -/
def Proposition2 : Prop :=
  ∀ (p k d : ℕ) (x : Fin p × Fin k → Vec d) (y : Fin p × Fin k → ℝ) (sgn : Fin p → ℝ)
    (θ : ℝ → Params p d) (s : ℝ → Fin p → Fin p × Fin k → ℝ) (α cy Cy : ℝ),
    0 < p → 0 < k → 1 / 2 ≤ α → α ≤ 1 → (k : ℝ) = ((p * k : ℕ) : ℝ) ^ (2 * (1 - α)) →
    0 < cy → (∀ i, cy ≤ |y i| ∧ |y i| ≤ Cy) →
    IsGradientFlow x y θ s → NoReactivation x θ → GroupInit x y sgn (θ 0) →
    (∀ j, normPlus x (θ 0 j).2 ^ 2 ≤ cy * ((p * k : ℕ) : ℝ) ^ α) →
    ∀ t, 0 ≤ t → ((p * k : ℕ) : ℝ) ^ α / cy * Real.log (Cy * ((p * k : ℕ) : ℝ) ^ α) ≤ t →
      loss x y (θ t) ≠ 0 →
      (2 * cy * ⨅ j, normPlus x (θ 0 j).2 ^ 2 / (2 + normPlus x (θ 0 j).2 ^ 2)) /
          ((p * k : ℕ) : ℝ) ^ α ≤ curvature x y (θ t) (paperSlope x (θ t)) ∧
      curvature x y (θ t) (paperSlope x (θ t)) ≤ 4 * Cy / ((p * k : ℕ) : ℝ) ^ α

/-- **Lemma 4** (curvature at initialization). As `p → ∞`, `√p (n μ(0) - β₀)` converges in law to
`𝓝(0, γ₀²)`. -/
def Lemma4 : Prop :=
  ∀ (n d : ℕ) (ν : Measure (ℝ × Vec d)) (K : ℝ), IsInitLaw ν K →
    ∀ (x : Fin n → Vec d) (y : Fin n → ℝ), y ≠ 0 → ∃ (β₀ : ℝ) (γ₀ : NNReal),
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (q : ℕ → Ω → ℝ × Vec d), iIndepFun q P → (∀ j, HasLaw (q j) ν P) →
        TendstoInDistribution (fun (p : ℕ) ω ↦ √p * (n * curvature x y (fun j : Fin p ↦ q j ω)
          (paperSlope x fun j : Fin p ↦ q j ω) - β₀)) atTop id (fun _ ↦ P) (gaussianReal 0 (γ₀ ^ 2))

/-- The constant `C(ε)` in the width of the transitions. -/
noncomputable def windowConst (ε : ℝ) : ℝ := (1 / √ε - 1) / (1 / √(1 - ε) - 1)

/-- **Theorem 2** (phase transitions). The number `p` of groups is fixed and their size `k` grows. In the
time unit `tₙ` the loss converges to a step function with a step at each `1/‖Dⱼ^∞‖`, and the
transition of group `j` takes a time of relative order `1/log n`. -/
def Theorem2 : Prop :=
  ∀ (p : ℕ) (d : ℕ → ℕ) (x : ∀ k, Fin p × Fin k → Vec (d k)) (y : ∀ k, Fin p × Fin k → ℝ)
    (sgn : ℕ → Fin p → ℝ) (θ : ∀ k, ℝ → Params p (d k)) (s : ∀ k, ℝ → Fin p → Fin p × Fin k → ℝ)
    (cy Cy m M : ℝ) (Dinf : Fin p → ℝ),
    0 < p → 0 < cy → 0 < m → (∀ k i, cy ≤ |y k i| ∧ |y k i| ≤ Cy) →
    (∀ k, IsGradientFlow (x k) (y k) (θ k) (s k)) → (∀ k, NoReactivation (x k) (θ k)) →
    (∀ k, GroupInit (x k) (y k) (sgn k) (θ k 0)) →
    (∀ k j, 0 < k → m ≤ normPlus (x k) (θ k 0 j).2 ∧ normPlus (x k) (θ k 0 j).2 ≤ M) →
    (∀ j, Tendsto (fun k ↦ groupSize (y k) j) atTop (𝓝 (Dinf j))) →
    (∀ t, 0 ≤ t → (∀ j, t ≠ 1 / Dinf j) →
      Tendsto (fun k ↦ loss (x k) (y k) (θ k (t * timeUnit p k))) atTop
        (𝓝 (1 / (2 * p) * ∑ j, if t < 1 / Dinf j then Dinf j ^ 2 else 0))) ∧
    ∀ j, ∃ T : ℝ → ℕ → ℝ, ∀ ε, 0 < ε → ε < 1 →
      (∀ᶠ k in atTop, 0 ≤ T ε k ∧
        groupLoss (x k) (y k) (θ k (T ε k)) j = ε / 2 * groupSize (y k) j ^ 2) ∧
      Tendsto (fun k ↦ T ε k / timeUnit p k) atTop (𝓝 (1 / Dinf j)) ∧
      Tendsto (fun k ↦ T ε k / T (1 - ε) k) atTop (𝓝 1) ∧
      Tendsto (fun k ↦ (T ε k - T (1 - ε) k) / timeUnit p k * Real.log ((p * k : ℕ) : ℝ)) atTop
        (𝓝 (2 / Dinf j * Real.log (windowConst ε))) ∧
      (ε < 1 / 2 → 1 < windowConst ε)

/-- **Proposition 3** (collapse of the second layer; repaired order of the constants). Without
Assumption 1 the loss can stay above `y₂²/4`, although all neurons are active on both examples. -/
def Proposition3 : Prop :=
  ∀ (w₀ : Fin 2 → Vec 2) (m M lam : ℝ), 0 < m → (∀ j i, m ≤ w₀ j i ∧ w₀ j i ≤ M) → 0 < lam →
    lam < m / M → ∃ δ > 0, ∃ Y > 0, ∀ (y : Fin 2 → ℝ) (θ : ℝ → Params 2 2) (s : ℝ → Fin 2 → Fin 2 → ℝ),
      y 0 * y 1 < 0 → |y 1 / y 0| = lam → Y ≤ |y 0| →
      IsGradientFlow (fun i ↦ EuclideanSpace.single i 1) y θ s →
      NoReactivation (fun i ↦ EuclideanSpace.single i 1) θ →
      (∀ j, (θ 0 j).2 = w₀ j ∧ |(θ 0 j).1| ≤ δ) →
      ∃ T, ∀ t, T ≤ t → y 1 ^ 2 / 4 ≤ loss (fun i ↦ EuclideanSpace.single i 1) y (θ t)

/-! ### Printed claims that fail -/

/-- Lemma 3 as printed: compact support, mean zero and `𝔼 x xᵀ = (λ/d) I`, without a sub-Gaussian
assumption. -/
def Lemma3Printed : Prop :=
  ∀ cx Cx cy Cy lam : ℝ, 0 < cx → 0 < cy → cx ≤ Cx → cy ≤ Cy → 0 < lam → ∃ C > 0,
    ∀ (n d : ℕ) (μ : Measure (Vec d × ℝ)) (ε : ℝ), 0 < n → 0 < ε → ε ≤ 1 →
      IsProbabilityMeasure μ → (∀ᵐ q ∂μ, cx ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ Cx) →
      (∀ᵐ q ∂μ, cy ≤ |q.2| ∧ |q.2| ≤ Cy) → (∀ v : Vec d, ∫ q, ⟪v, q.1⟫_ℝ ∂μ = 0) →
      (∀ v : Vec d, ∫ q, ⟪v, q.1⟫_ℝ ^ 2 ∂μ = lam / d * ‖v‖ ^ 2) →
      C * (n ^ 2 + n * Real.log (1 / ε)) ≤ d →
      (Measure.pi fun _ : Fin n ↦ μ) {D | ¬ LowCorrelation (fun i ↦ (D i).1) cx cy Cy} ≤
        ENNReal.ofReal ε

/-- The upper bound of Lemma 7 as printed, without `‖XᵀX - D_X‖`. -/
def Lemma7UpperPrinted : Prop :=
  ∀ (n p d : ℕ) (x : Fin n → Vec d) (y : Fin n → ℝ) (θ : Params p d) (Cx : ℝ),
    (∀ i, ‖x i‖ ≤ Cx) → loss x y θ ≠ 0 →
      curvature x y θ (paperSlope x θ) ≤ 2 / n * Cx ^ 2 *
        ⨆ i, (1 / p) * ∑ j, ((θ j).1 ^ 2 + ‖(θ j).2‖ ^ 2) * paperSlope x θ j i

/-- The second part of Lemma 5 as printed, for arbitrary non-zero inputs. -/
def Lemma5NecessityPrinted : Prop :=
  ∀ (n p d : ℕ) (ν : Measure (ℝ × Vec d)) (K : ℝ), IsInitLaw ν K →
    ∀ (x : Fin n → Vec d) (y : Fin n → ℝ) (ε : ℝ), 0 < n → 0 < ε → (∀ i, x i ≠ 0) → (∀ i, y i ≠ 0) →
      p ≤ 3 * Real.log (n / ε) - 2 →
      initMeasure p ν {θ | WellInitialized x y θ} ≤ ENNReal.ofReal (1 - ε)

/-- **Conjecture 1**, read as a claim about orders: the constants do not depend on `n`, `p`, `d` nor on the
individual labels. Only the lower bound `⟨μ_∞⟩ ≥ c/√n` is kept from `⟨μ_∞⟩ = C₂/√n`, and the hypotheses of
Proposition 1 (gap `Δ`, large dimension) are granted. -/
def Conjecture1 : Prop :=
  ∀ cx Cx cy Cy Δ K ε : ℝ, 0 < cx → 0 < cy → cx ≤ Cx → cy ≤ Cy → 0 < Δ → 0 < K → 0 < ε → ε < 1 →
    ∃ C₁ > 0, ∃ c > 0, ∀ (n p d : ℕ) (ν : Measure (ℝ × Vec d)) (x : Fin n → Vec d) (y : Fin n → ℝ),
      0 < n → 0 < p → IsInitLaw ν K → (∀ᵐ q ∂ν, Δ ≤ q.1 ^ 2 - ‖q.2‖ ^ 2) →
      DataBounds x y cx Cx cy Cy → OrthogonalInputs x →
      C₁ * Real.log (n / ε) ≤ p → C₁ * extinctionDim n p ε ≤ d →
      initMeasure p ν {θ₀ | ¬ ∀ θ s, IsGradientFlow x y θ s → NoReactivation x θ → θ 0 = θ₀ →
        Tendsto (fun t ↦ loss x y (θ t)) atTop (𝓝 0) ∧
        ∀ᶠ t in atTop, c / √n ≤ averageCurvature x y θ s t} ≤ ENNReal.ofReal ε

/-- **Conjecture 1 for balanced labels** and orthonormal inputs: every example shares its label sign with at
least `β n` examples. The constants `c` and `C` depend only on `β` and the bounds on the outputs. -/
def BalancedConjecture1 : Prop :=
  ∀ cy Cy β : ℝ, 0 < cy → cy ≤ Cy → 0 < β → ∃ c > 0, ∃ C > 0, ∀ Δ K ε : ℝ, 0 < Δ → 0 < K → 0 < ε → ε < 1 →
    ∃ C₁ > 0, ∃ n₀ : ℕ, ∀ (n p d : ℕ) (ν : Measure (ℝ × Vec d)) (x : Fin n → Vec d) (y : Fin n → ℝ),
      n₀ ≤ n → 0 < p → IsInitLaw ν K → (∀ᵐ q ∂ν, Δ ≤ q.1 ^ 2 - ‖q.2‖ ^ 2) →
      DataBounds x y 1 1 cy Cy → OrthogonalInputs x →
      (∀ i, β * n ≤ (Finset.univ.filter fun k ↦ 0 < y i * y k).card) →
      C₁ * Real.log (n / ε) ≤ p → C₁ * extinctionDim n p ε ≤ d →
      initMeasure p ν {θ₀ | ¬ ∀ θ s, IsGradientFlow x y θ s → NoReactivation x θ → θ 0 = θ₀ →
        Tendsto (fun t ↦ loss x y (θ t)) atTop (𝓝 0) ∧
        ∀ᶠ t in atTop, c / √n ≤ averageCurvature x y θ s t ∧ averageCurvature x y θ s t ≤ C / √n} ≤
          ENNReal.ofReal ε

end ShallowRelu

import Mathlib

/-!
# Definitions

Objects of L. Dana, L. Pillaud-Vivien, F. Bach, *Convergence of Shallow ReLU Networks on Weakly
Interacting Data* (NeurIPS 2025, arXiv:2502.16977v2).
The data are indexed by a finite type `ι`, so that `n` is `Fintype.card ι`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace ShallowRelu

/-- The input space `ℝᵈ` with its Euclidean norm. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Parameters `θ = (aⱼ, wⱼ)ⱼ` of a network with `p` neurons. -/
abbrev Params (p d : ℕ) := Fin p → ℝ × Vec d

variable {ι : Type*} [Fintype ι] {p d : ℕ}

/-- The rectified linear unit `σ(z) = max(0, z)`. -/
noncomputable def relu (z : ℝ) : ℝ := max 0 z

/-- The network `h_θ(x) = (1/p) ∑ⱼ aⱼ σ(⟨wⱼ, x⟩)`. -/
noncomputable def network (θ : Params p d) (x : Vec d) : ℝ :=
  (1 / p) * ∑ j, (θ j).1 * relu ⟪(θ j).2, x⟫_ℝ

/-- The residual `rᵢ = yᵢ - h_θ(xᵢ)`. -/
noncomputable def residual (x : ι → Vec d) (y : ι → ℝ) (θ : Params p d) (i : ι) : ℝ :=
  y i - network θ (x i)

/-- The loss `L(θ) = (1/2n) ∑ᵢ rᵢ²`. -/
noncomputable def loss (x : ι → Vec d) (y : ι → ℝ) (θ : Params p d) : ℝ :=
  (1 / (2 * Fintype.card ι)) * ∑ i, residual x y θ i ^ 2

/-- `s j i` is an admissible value of `σ'(⟨wⱼ, xᵢ⟩)`: it is `1` on active neurons, `0` on strictly
inactive ones, and anything in `[0, 1]` at the kink. -/
def IsReluSlope (x : ι → Vec d) (θ : Params p d) (s : Fin p → ι → ℝ) : Prop :=
  ∀ j i, 0 ≤ s j i ∧ s j i ≤ 1 ∧ (0 < ⟪(θ j).2, x i⟫_ℝ → s j i = 1) ∧
    (⟪(θ j).2, x i⟫_ℝ < 0 → s j i = 0)

/-- The paper's choice of slope, `1_{⟨wⱼ, xᵢ⟩ > 0}`. -/
noncomputable def paperSlope (x : ι → Vec d) (θ : Params p d) (j : Fin p) (i : ι) : ℝ :=
  if 0 < ⟪(θ j).2, x i⟫_ℝ then 1 else 0

/-- The direction `-p ∇L(θ)` for the slopes `s`: the right-hand sides
`(1/n) ∑ᵢ rᵢ ⟨wⱼ, xᵢ⟩₊` for `aⱼ` and `(aⱼ/n) ∑ᵢ rᵢ sⱼᵢ xᵢ` for `wⱼ`. -/
noncomputable def velocity (x : ι → Vec d) (y : ι → ℝ) (θ : Params p d) (s : Fin p → ι → ℝ)
    (j : Fin p) : ℝ × Vec d :=
  ((1 / Fintype.card ι) * ∑ i, residual x y θ i * relu ⟪(θ j).2, x i⟫_ℝ,
    ((θ j).1 / Fintype.card ι) • ∑ i, (residual x y θ i * s j i) • x i)

/-- The local-PL curvature `μ = p ‖∇L(θ)‖² / L(θ)`, where `∇L(θ) = -velocity / p`. -/
noncomputable def curvature (x : ι → Vec d) (y : ι → ℝ) (θ : Params p d) (s : Fin p → ι → ℝ) : ℝ :=
  (1 / p) * (∑ j, ((velocity x y θ s j).1 ^ 2 + ‖(velocity x y θ s j).2‖ ^ 2)) / loss x y θ

/-- **Gradient flow** `dθ/dt = -p ∇L(θ)` for `t ≥ 0`: an absolutely continuous curve that solves the
equation at almost every time, with admissible slopes `s t`. -/
structure IsGradientFlow (x : ι → Vec d) (y : ι → ℝ) (θ : ℝ → Params p d)
    (s : ℝ → Fin p → ι → ℝ) : Prop where
  ac (j : Fin p) (T : ℝ) (hT : 0 ≤ T) : AbsolutelyContinuousOnInterval (fun t ↦ θ t j) 0 T
  slope (t : ℝ) (ht : 0 ≤ t) : IsReluSlope x (θ t) (s t)
  ode : ∀ᵐ t, 0 < t → ∀ j, HasDerivAt (fun τ ↦ θ τ j) (velocity x y (θ t) (s t) j) t

/-- The trajectories selected by the paper for orthogonal data: a deactivated neuron stays so. -/
def NoReactivation (x : ι → Vec d) (θ : ℝ → Params p d) : Prop :=
  ∀ j i t₀ t, 0 ≤ t₀ → t₀ ≤ t → ⟪(θ t₀ j).2, x i⟫_ℝ ≤ 0 → ⟪(θ t j).2, x i⟫_ℝ ≤ 0

/-- The average-PL curvature `⟨μ(t)⟩ = (1/t) ∫₀ᵗ μ(u) du`. -/
noncomputable def averageCurvature (x : ι → Vec d) (y : ι → ℝ) (θ : ℝ → Params p d)
    (s : ℝ → Fin p → ι → ℝ) (t : ℝ) : ℝ :=
  (1 / t) * ∫ u in (0 : ℝ)..t, curvature x y (θ u) (s u)

/-! ### Data -/

/-- The constants `C_x⁻ ≤ ‖xᵢ‖ ≤ C_x⁺` and `C_y⁻ ≤ |yᵢ| ≤ C_y⁺`, bounded away from `0`. -/
structure DataBounds (x : ι → Vec d) (y : ι → ℝ) (cx Cx cy Cy : ℝ) : Prop where
  cx_pos : 0 < cx
  cy_pos : 0 < cy
  le_norm (i : ι) : cx ≤ ‖x i‖
  norm_le (i : ι) : ‖x i‖ ≤ Cx
  le_abs (i : ι) : cy ≤ |y i|
  abs_le (i : ι) : |y i| ≤ Cy

/-- The interaction `‖XᵀX - D_X‖` between inputs, in operator norm. -/
noncomputable def interaction [DecidableEq ι] (x : ι → Vec d) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.gram ℝ x - Matrix.diagonal fun i ↦ ‖x i‖ ^ 2)‖

/-- **Assumption 2** (low correlated inputs):
`‖XᵀX - D_X‖ < (C_x⁻)² / (2√n) · C_y⁻ / C_y⁺`. -/
def LowCorrelation [DecidableEq ι] (x : ι → Vec d) (cx cy Cy : ℝ) : Prop :=
  interaction x < cx ^ 2 / (2 * √(Fintype.card ι)) * (cy / Cy)

/-- Orthogonal inputs. -/
def OrthogonalInputs (x : ι → Vec d) : Prop := Pairwise fun i k ↦ ⟪x i, x k⟫_ℝ = 0

/-! ### Initialization -/

/-- The joint law of one neuron `(a, w)`: symmetric in `a` and rotation invariant in `w`, without mass
at `a = 0` or `w = 0`, and sub-Gaussian with parameter `K`. -/
structure IsInitLaw (ν : Measure (ℝ × Vec d)) (K : ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  sign_symm : ν.map (fun q ↦ (-q.1, q.2)) = ν
  rotation (O : Vec d ≃ₗᵢ[ℝ] Vec d) : ν.map (fun q ↦ (q.1, O q.2)) = ν
  fst_ne : ∀ᵐ q ∂ν, q.1 ≠ 0
  snd_ne : ∀ᵐ q ∂ν, q.2 ≠ 0
  K_pos : 0 < K
  subgaussian : ∫⁻ q, ENNReal.ofReal (Real.exp ((q.1 ^ 2 + ‖q.2‖ ^ 2) / K ^ 2)) ∂ν ≤ 2

/-- **Assumption 1** (asymmetric norm at initialization): `|aⱼ(0)| ≥ ‖wⱼ(0)‖`. -/
def Asymmetric (ν : Measure (ℝ × Vec d)) : Prop := ∀ᵐ q ∂ν, ‖q.2‖ ≤ |q.1|

/-- The law of the network at initialization: `p` independent neurons of law `ν`. -/
noncomputable def initMeasure (p : ℕ) (ν : Measure (ℝ × Vec d)) : Measure (Params p d) :=
  Measure.pi fun _ ↦ ν

/-- The event `𝓘` of Lemma 5: each example is activated by a neuron with the sign of its label. -/
def WellInitialized (x : ι → Vec d) (y : ι → ℝ) (θ : Params p d) : Prop :=
  ∀ i, ∃ j, 0 < ⟪(θ j).2, x i⟫_ℝ ∧ 0 < (θ j).1 * y i

/-- `max_{j,i} ⟨wⱼ, xᵢ⟩₊`. -/
noncomputable def maxActivation (x : ι → Vec d) (θ : Params p d) : ℝ :=
  ⨆ ji : Fin p × ι, relu ⟪(θ ji.1).2, x ji.2⟫_ℝ

/-- The conclusion of Theorem 1, for every gradient flow started at `θ₀`: the loss tends to `0`, the
limit of the average curvature is at least `C/n`, and the curvature is at least
`(C/n) minᵢ |1 - rᵢ/yᵢ|` at all times. -/
def ConvergesAtRate (x : ι → Vec d) (y : ι → ℝ) (C : ℝ) (θ₀ : Params p d) : Prop :=
  ∀ θ s, IsGradientFlow x y θ s → θ 0 = θ₀ →
    Filter.Tendsto (fun t ↦ loss x y (θ t)) Filter.atTop (nhds 0) ∧
    (loss x y θ₀ ≠ 0 → ∀ c < C / Fintype.card ι,
      ∀ᶠ t in Filter.atTop, c ≤ averageCurvature x y θ s t) ∧
    ∀ t, 0 ≤ t → loss x y (θ t) ≠ 0 → ∀ σ, IsReluSlope x (θ t) σ →
      C / Fintype.card ι * ⨅ i, |1 - residual x y (θ t) i / y i| ≤ curvature x y (θ t) σ

/-! ### Group initialization (Section 4) -/

/-- `‖w‖₊ = (∑ᵢ ⟨w, xᵢ⟩₊²)^{1/2}`. -/
noncomputable def normPlus (x : ι → Vec d) (w : Vec d) : ℝ := √(∑ i, relu ⟪w, x i⟫_ℝ ^ 2)

/-- **Group initialization**: orthonormal inputs `x (j, i)` in `p` groups of `k`, the outputs of group
`j` have sign `sgn j`, and neuron `j` is active exactly on group `j`, with `aⱼ = sⱼ ‖wⱼ‖₊`. -/
structure GroupInit {k : ℕ} (x : Fin p × Fin k → Vec d) (y : Fin p × Fin k → ℝ) (sgn : Fin p → ℝ)
    (θ₀ : Params p d) : Prop where
  orthonormal : Orthonormal ℝ x
  sign (j : Fin p) : sgn j = 1 ∨ sgn j = -1
  label (j : Fin p) (i : Fin k) : 0 < sgn j * y (j, i)
  own (j : Fin p) (i : Fin k) : 0 < ⟪(θ₀ j).2, x (j, i)⟫_ℝ
  other (j q : Fin p) (i : Fin k) : q ≠ j → ⟪(θ₀ j).2, x (q, i)⟫_ℝ ≤ 0
  amplitude (j : Fin p) : (θ₀ j).1 = sgn j * normPlus x (θ₀ j).2

/-- The loss `Lʲ = (1/2k) ∑ᵢ (rᵢʲ)²` of group `j`. -/
noncomputable def groupLoss {k : ℕ} (x : Fin p × Fin k → Vec d) (y : Fin p × Fin k → ℝ)
    (θ : Params p d) (j : Fin p) : ℝ :=
  (1 / (2 * k)) * ∑ i, residual x y θ (j, i) ^ 2

/-- `‖Dⱼ‖ = ((1/k) ∑ᵢ (yᵢʲ)²)^{1/2}`. -/
noncomputable def groupSize {k : ℕ} (y : Fin p × Fin k → ℝ) (j : Fin p) : ℝ :=
  √((1 / k) * ∑ i, y (j, i) ^ 2)

/-- The time unit `tₙ = (√(np)/4) log(np)` of Theorem 2, with `n = pk`. -/
noncomputable def timeUnit (p k : ℕ) : ℝ :=
  √((p * k : ℕ) * p) / 4 * Real.log ((p * k : ℕ) * p)

end ShallowRelu

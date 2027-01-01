import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Optimization.GradientDescent.Basic

/-!
# Definitions

Objects of J. Wu, P. Marion, P. L. Bartlett, *Large Stepsizes Accelerate Gradient Descent for
Regularized Logistic Regression* (NeurIPS 2025, arXiv:2506.02336v2).
Names in brackets are those of the paper.
-/

open Real MeasureTheory
open scoped InnerProductSpace

namespace LargeStepsizes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}

/-- The logistic loss `ℓ(z) = ln(1 + exp(-z))`. -/
noncomputable def logisticLoss (z : ℝ) : ℝ := log (1 + exp (-z))

/-- The logistic empirical risk `L(w) = (1/n) ∑ᵢ ℓ(yᵢ xᵢᵀw)`. -/
noncomputable def empRisk (x : Fin n → H) (y : Fin n → ℝ) (w : H) : ℝ :=
  (1 / n) * ∑ i, logisticLoss (y i * ⟪x i, w⟫_ℝ)

/-- The objective (1), `L̃(w) = L(w) + (λ/2)‖w‖²`. -/
noncomputable def regRisk (x : Fin n → H) (y : Fin n → ℝ) (lam : ℝ) (w : H) : ℝ :=
  empRisk x y w + lam / 2 * ‖w‖ ^ 2

/-- The iterates (GD): `w₀` is given and `wₜ₊₁ = wₜ - η ∇L̃(wₜ)`. -/
noncomputable def gd [CompleteSpace H] (x : Fin n → H) (y : Fin n → ℝ) (lam η : ℝ) (w₀ : H)
    (t : ℕ) : H :=
  TauCeti.gradientDescent (regRisk x y lam) η w₀ t

/-- **Assumption 1** (bounded and separable data), with margin `γ` and unit vector `wStar`. -/
structure BoundedSeparable (x : Fin n → H) (y : Fin n → ℝ) (γ : ℝ) (wStar : H) : Prop where
  norm_le (i : Fin n) : ‖x i‖ ≤ 1
  label (i : Fin n) : y i = 1 ∨ y i = -1
  margin_pos : 0 < γ
  margin_le_one : γ ≤ 1
  norm_wStar : ‖wStar‖ = 1
  margin (i : Fin n) : γ ≤ y i * ⟪x i, wStar⟫_ℝ

/-- The dataset of Theorem 3: `x₁ = (γ, 0.9)`, `x₂ = (γ, -0.5)`; its labels are both `1`. -/
noncomputable def hardData (γ : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[γ, 9 / 10], !₂[γ, -1 / 2]]

/-! ### Population risk (Section 3) -/

/-- **Assumption 2** (bounded and separable distribution) for the law `P` of `(x, y)`. -/
structure PopulationSeparable [MeasurableSpace H] (P : Measure (H × ℝ)) (γ : ℝ) (wStar : H) :
    Prop where
  label : ∀ᵐ p ∂P, p.2 = 1 ∨ p.2 = -1
  norm_le : ∀ᵐ p ∂P, ‖p.1‖ ≤ 1
  margin_pos : 0 < γ
  norm_wStar : ‖wStar‖ = 1
  margin : ∀ᵐ p ∂P, γ ≤ p.2 * ⟪p.1, wStar⟫_ℝ

/-- The population risk `E ln(1 + exp(-y xᵀw))`. -/
noncomputable def popRisk [MeasurableSpace H] (P : Measure (H × ℝ)) (w : H) : ℝ :=
  ∫ p, logisticLoss (p.2 * ⟪p.1, w⟫_ℝ) ∂P

/-- The empirical Rademacher complexity `E_σ sup_{‖w‖ ≤ B} (1/n) |∑ᵢ σᵢ xᵢᵀw|` of linear predictors
of norm at most `B`. The signs `σᵢ = ±1` are encoded by `s : Fin n → Bool`. -/
noncomputable def linearRademacher (B : ℝ) (x : Fin n → H) : ℝ :=
  (1 / 2 ^ n) * ∑ s : Fin n → Bool,
    ⨆ w : Metric.closedBall (0 : H) B,
      (1 / n) * |∑ i, (if s i then 1 else -1) * ⟪x i, (w : H)⟫_ℝ|

/-! ### Support vectors (Section 4 and Appendix D.1) -/

/-- The feasible set of the dual margin problem: `yᵢ βᵢ ≥ 0` for all `i`. -/
def dualFeasible (y : Fin n → ℝ) : Set (Fin n → ℝ) := {β | ∀ i, 0 ≤ y i * β i}

/-- The dual margin objective `-½ βᵀXXᵀβ + βᵀy`; here `βᵀXXᵀβ = ‖∑ᵢ βᵢxᵢ‖²`. -/
noncomputable def dualObjective (x : Fin n → H) (y β : Fin n → ℝ) : ℝ :=
  -(1 / 2) * ‖∑ i, β i • x i‖ ^ 2 + ∑ i, β i * y i

/-- **Assumption 3** (support vectors condition): for a dual solution `β`, the support vectors with
nonzero dual variables, `S₊ = {i | yᵢβᵢ > 0}`, span the same space as the whole dataset. -/
def SupportVectorsSpan (x : Fin n → H) (y : Fin n → ℝ) : Prop :=
  ∃ β ∈ dualFeasible y, IsMaxOn (dualObjective x y) (dualFeasible y) β ∧
    Submodule.span ℝ (x '' {i | 0 < y i * β i}) = Submodule.span ℝ (Set.range x)

/-- The critical stepsize `1 / (λ ln(1/λ))`. -/
noncomputable def etaCrit (lam : ℝ) : ℝ := 1 / (lam * log (1 / lam))

end LargeStepsizes

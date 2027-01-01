import LargeStepsizes.Defs
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Statements

The results of the paper, as propositions kept apart from their proofs so they can be reviewed and
frozen first. **Nothing in this file is proved.** Every departure from the printed text is listed in
`DEVIATIONS.md`; the tags `[D1]`, `[D2]`, … below refer to it.

Conventions: `L̃ = regRisk x y lam`, `wₜ = gd x y lam η w₀ t`, and `min L̃` is written `L̃(wMin)` for
a minimizer `wMin`, which exists and is unique by `ExistsUniqueMinimizer`.
-/

open Real MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace LargeStepsizes

universe u

/-- Section 2: for `λ > 0` the minimizer `w_λ` of `L̃` exists and is unique. -/
def ExistsUniqueMinimizer : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (n : ℕ) (x : Fin n → H) (y : Fin n → ℝ) (lam : ℝ), 0 < lam →
    ∃! w, IsMinOn (regRisk x y lam) Set.univ w

/-- **Lemma 1** (EoS bounds). -/
def Lemma1 : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (n : ℕ) (x : Fin n → H) (y : Fin n → ℝ) (γ : ℝ) (wStar : H) (lam η : ℝ),
    0 < n → BoundedSeparable x y γ wStar → 0 < lam → 0 < η → η * lam ≤ 1 / 2 →
    ∀ t : ℕ, 1 ≤ t →
      (1 / t) * ∑ k ∈ Finset.range t, empRisk x y (gd x y lam η 0 k) ≤
          10 * ((η ^ 2 + log (exp 1 + γ ^ 2 * min (η * t) (1 / lam)) ^ 2) /
            (γ ^ 2 * min (η * t) (1 / lam))) ∧
        ‖gd x y lam η 0 t‖ ≤ 4 * ((η + log (exp 1 + γ ^ 2 * min (η * t) (1 / lam))) / γ)

/-! ### Small regularization -/

/-- The phase transition time of Theorem 1. -/
noncomputable def tau₁ (C₂ γ η : ℝ) (n : ℕ) : ℝ :=
  C₂ / γ ^ 2 * max η (max n (n * log n / η))

/-- Theorem 1 with given constants. -/
def Theorem1With (C₁ C₂ C₃ : ℝ) : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (n : ℕ) (x : Fin n → H) (y : Fin n → ℝ) (γ : ℝ) (wStar : H) (lam η : ℝ) (wMin : H),
    2 ≤ n → BoundedSeparable x y γ wStar → 0 < lam → 0 < η →
    lam ≤ γ ^ 2 / (C₁ * n * log n) →
    η ≤ min (γ / √(C₁ * lam)) (γ ^ 2 / (C₁ * n * lam)) →
    IsMinOn (regRisk x y lam) Set.univ wMin →
      -- phase transition: `L̃(wₜ)` is nonincreasing from step `τ` on
      (∀ s t : ℕ, tau₁ C₂ γ η n ≤ s → s ≤ t →
        regRisk x y lam (gd x y lam η 0 t) ≤ regRisk x y lam (gd x y lam η 0 s)) ∧
      -- the stable phase
      ∀ t : ℕ, tau₁ C₂ γ η n ≤ t →
        regRisk x y lam (gd x y lam η 0 t) - regRisk x y lam wMin ≤
            C₃ * exp (-(lam * η * (t - tau₁ C₂ γ η n))) ∧
          ‖gd x y lam η 0 t - wMin‖ ≤
            C₃ * ((η + log (γ ^ 2 / lam)) / γ) * exp (-(lam * η * (t - tau₁ C₂ γ η n)) / 2)

/-- **Theorem 1** (Convergence under small regularization). The constants are universal: they do not
depend on the space, the data, `λ` or `η`. -/
def Theorem1 : Prop := ∃ C₁ > 1, ∃ C₂ > 1, ∃ C₃ > 1, Theorem1With.{u} C₁ C₂ C₃

/-- **Corollary 2** (Step complexity under small regularization), for the constant `C₁` of any valid
instance of Theorem 1. First part: some `t` in the stated range works, for `ε < 1`. Second part: all
later `t` work, for `ε ≤ 1/2`. [D1] -/
def Corollary2 : Prop :=
  ∀ C₁ > 1, ∀ C₂ > 1, ∀ C₃ > 1, Theorem1With.{u} C₁ C₂ C₃ → ∃ C₄ > 1,
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (n : ℕ) (x : Fin n → H) (y : Fin n → ℝ) (γ : ℝ) (wStar : H) (lam η ε : ℝ) (wMin : H),
    2 ≤ n → BoundedSeparable x y γ wStar → 0 < lam → 0 < ε →
    lam ≤ γ ^ 2 / (C₁ * n * log n) →
    η = min (γ / √(C₁ * lam)) (γ ^ 2 / (C₁ * n * lam)) →
    IsMinOn (regRisk x y lam) Set.univ wMin →
      (ε < 1 → ∃ t : ℕ, t ≤ C₄ * max (1 / (γ * √lam)) (n / γ ^ 2) * log (1 / ε) ∧
        regRisk x y lam (gd x y lam η 0 t) - regRisk x y lam wMin ≤ ε) ∧
      (ε ≤ 1 / 2 → ∀ t : ℕ, C₄ * max (1 / (γ * √lam)) (n / γ ^ 2) * log (1 / ε) ≤ t →
        regRisk x y lam (gd x y lam η 0 t) - regRisk x y lam wMin ≤ ε)

/-! ### The lower bound -/

/-- **Theorem 3** (A lower bound), repaired: the printed numerator `ln(1/ε)` is replaced by
`1 + ln(C₂ λ ln²(1/λ) / ε)`. [D2] -/
def Theorem3 : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 / 10 → ∃ C₁ > 1, ∃ C₂ > 1, ∃ C₃ > 1,
  ∀ (lam ε η : ℝ) (wMin : EuclideanSpace ℝ (Fin 2)),
    0 < lam → lam < 1 / C₁ → 0 < ε → ε < C₂ * lam * log (1 / lam) ^ 2 → 0 < η →
    IsMinOn (regRisk (hardData γ) 1 lam) Set.univ wMin →
    Antitone (fun t ↦ regRisk (hardData γ) 1 lam (gd (hardData γ) 1 lam η 0 t)) →
    ∀ t : ℕ, regRisk (hardData γ) 1 lam (gd (hardData γ) 1 lam η 0 t) -
        regRisk (hardData γ) 1 lam wMin ≤ ε →
      (1 + log (C₂ * lam * log (1 / lam) ^ 2 / ε)) / (C₃ * lam * log (1 / lam) ^ 2) ≤ t

/-- The printed bound of Theorem 3 on the smaller range `ε ≤ λ²`. [D2] -/
def Theorem3SmallError : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 / 10 → ∃ C₁ > 1, ∃ C₃ > 1,
  ∀ (lam ε η : ℝ) (wMin : EuclideanSpace ℝ (Fin 2)),
    0 < lam → lam < 1 / C₁ → 0 < ε → ε ≤ lam ^ 2 → 0 < η →
    IsMinOn (regRisk (hardData γ) 1 lam) Set.univ wMin →
    Antitone (fun t ↦ regRisk (hardData γ) 1 lam (gd (hardData γ) 1 lam η 0 t)) →
    ∀ t : ℕ, regRisk (hardData γ) 1 lam (gd (hardData γ) 1 lam η 0 t) -
        regRisk (hardData γ) 1 lam wMin ≤ ε →
      log (1 / ε) / (C₃ * lam * log (1 / lam) ^ 2) ≤ t

/-! ### General regularization -/

/-- The phase transition time of Theorem 4. -/
noncomputable def tau₄ (C₂ γ η : ℝ) : ℝ := C₂ * max 1 (η ^ 2) / γ ^ 2

/-- Theorem 4 with given constants. -/
def Theorem4With (C₁ C₂ C₃ : ℝ) : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (n : ℕ) (x : Fin n → H) (y : Fin n → ℝ) (γ : ℝ) (wStar : H) (lam η : ℝ) (wMin : H),
    0 < n → BoundedSeparable x y γ wStar → 0 < lam → 0 < η →
    lam ≤ γ ^ 2 / C₁ → η ≤ (γ ^ 2 / (C₁ * lam)) ^ (1 / 3 : ℝ) →
    IsMinOn (regRisk x y lam) Set.univ wMin →
      (∀ s t : ℕ, tau₄ C₂ γ η ≤ s → s ≤ t →
        regRisk x y lam (gd x y lam η 0 t) ≤ regRisk x y lam (gd x y lam η 0 s)) ∧
      ∀ t : ℕ, tau₄ C₂ γ η ≤ t →
        regRisk x y lam (gd x y lam η 0 t) - regRisk x y lam wMin ≤
            C₃ / η * exp (-(lam * η * (t - tau₄ C₂ γ η))) ∧
          ‖gd x y lam η 0 t - wMin‖ ≤
            C₃ * ((η + log (γ ^ 2 / lam)) / γ) * exp (-(lam * η * (t - tau₄ C₂ γ η)) / 2)

/-- **Theorem 4** (Convergence under general regularization). The constants are universal. -/
def Theorem4 : Prop := ∃ C₁ > 1, ∃ C₂ > 1, ∃ C₃ > 1, Theorem4With.{u} C₁ C₂ C₃

/-- **Corollary 5** (Step complexity under general regularization), for the constant `C₁` of any
valid instance of Theorem 4; same two readings as in `Corollary2`. [D1] -/
def Corollary5 : Prop :=
  ∀ C₁ > 1, ∀ C₂ > 1, ∀ C₃ > 1, Theorem4With.{u} C₁ C₂ C₃ → ∃ C₄ > 1,
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (n : ℕ) (x : Fin n → H) (y : Fin n → ℝ) (γ : ℝ) (wStar : H) (lam η ε : ℝ) (wMin : H),
    0 < n → BoundedSeparable x y γ wStar → 0 < lam → 0 < ε →
    lam ≤ γ ^ 2 / C₁ → η = (γ ^ 2 / (C₁ * lam)) ^ (1 / 3 : ℝ) →
    IsMinOn (regRisk x y lam) Set.univ wMin →
      (ε < 1 → ∃ t : ℕ, t ≤ C₄ * (log (1 / ε) / (γ * lam) ^ (2 / 3 : ℝ)) ∧
        regRisk x y lam (gd x y lam η 0 t) - regRisk x y lam wMin ≤ ε) ∧
      (ε ≤ 1 / 2 → ∀ t : ℕ, C₄ * (log (1 / ε) / (γ * lam) ^ (2 / 3 : ℝ)) ≤ t →
        regRisk x y lam (gd x y lam η 0 t) - regRisk x y lam wMin ≤ ε)

/-! ### Population risk -/

/-- **External result, assumed and not proved in the paper**: Theorem 1 of Srebro, Sridharan and
Tewari, *Smoothness, low noise and fast rates* (arXiv:1009.3896), for linear predictors `x ↦ xᵀw`
with `‖w‖ ≤ B` on the unit ball. The loss `φ(·, y)` is nonnegative and `M`-smooth, and at most `b` on
`[-B, B]`; `R` is any bound on the worst-case Rademacher complexity. [D3] -/
def SrebroSridharanTewari : Prop :=
  ∃ K > 0,
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (P : Measure (H × ℝ)) [IsProbabilityMeasure P] (φ : ℝ → ℝ → ℝ) (M : NNReal) (b B R δ : ℝ)
    (n : ℕ),
    2 ≤ n → 0 < B → 0 < δ → δ < 1 → Measurable (Function.uncurry φ) →
    (∀ᵐ p ∂P, ‖p.1‖ ≤ 1) →
    (∀ᵐ p ∂P, Differentiable ℝ (φ · p.2) ∧ LipschitzWith M (deriv (φ · p.2)) ∧
      (∀ s, 0 ≤ φ s p.2) ∧ ∀ s, |s| ≤ B → φ s p.2 ≤ b) →
    (∀ x : Fin n → H, (∀ i, ‖x i‖ ≤ 1) → linearRademacher B x ≤ R) →
    Measure.pi (fun _ : Fin n ↦ P) {S | ¬ ∀ w : H, ‖w‖ ≤ B →
      let Lhat := (1 / n) * ∑ i, φ ⟪(S i).1, w⟫_ℝ (S i).2
      ∫ p, φ ⟪p.1, w⟫_ℝ p.2 ∂P ≤
        Lhat + K * (√Lhat * (√M * log n ^ (3 / 2 : ℝ) * R + √(b * log (1 / δ) / n)) +
          M * log n ^ 3 * R ^ 2 + b * log (1 / δ) / n)} ≤ ENNReal.ofReal δ

/-- **Proposition 6** (A population risk bound), uniformly in `w`: outside an event of probability
at most `δ`, the bound holds for every `w`. [D3] [D4] -/
def Proposition6 : Prop :=
  ∃ C > 1,
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (P : Measure (H × ℝ)) [IsProbabilityMeasure P] (γ : ℝ) (wStar : H) (δ : ℝ) (n : ℕ),
    2 ≤ n → PopulationSeparable P γ wStar → 0 < δ → δ < 1 →
    Measure.pi (fun _ : Fin n ↦ P) {S | ¬ ∀ w : H,
      popRisk P w ≤ C * (empRisk (fun i ↦ (S i).1) (fun i ↦ (S i).2) w +
        max 1 (‖w‖ ^ 2) * (log n ^ 3 + log (1 / δ)) / n)} ≤ ENNReal.ofReal δ

/-- What the paper proves: Proposition 6 follows from the external theorem. [D3] -/
def Proposition6OfSrebro : Prop := SrebroSridharanTewari.{u} → Proposition6.{u}

/-! ### The critical stepsize -/

/-- **Theorem 7** (The critical stepsize). -/
def Theorem7 : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    (n : ℕ) (x : Fin n → H) (y : Fin n → ℝ) (γ : ℝ) (wStar : H),
    0 < n → BoundedSeparable x y γ wStar → SupportVectorsSpan x y →
    ∃ C₁ > 1, ∃ C₂ > 1, ∀ (lam : ℝ) (wMin : H), 0 < lam → lam ≤ 1 / C₁ →
      IsMinOn (regRisk x y lam) Set.univ wMin →
      -- small stepsizes: local convergence, with one radius for all of them
      (∃ r > 0, ∀ (η : ℝ) (w₀ : H), 0 < η → η ≤ etaCrit lam / C₂ → ‖w₀ - wMin‖ < r →
        Tendsto (fun t ↦ regRisk x y lam (gd x y lam η w₀ t)) atTop
          (𝓝 (regRisk x y lam wMin))) ∧
      -- large stepsizes: divergence from almost every initialization
      ∃ ε > 0, ∀ η : ℝ, C₂ * etaCrit lam ≤ η →
        ∀ᵐ w₀ : H, ∃ᶠ t in atTop, ε < regRisk x y lam (gd x y lam η w₀ t) - regRisk x y lam wMin

/-- **Theorem 8** (A 1-dimensional analysis), for `ε ≤ 1`. The constants depend on the data only.
[D5] -/
def Theorem8 : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (n : ℕ) (x : Fin n → H) (y : Fin n → ℝ) (γ : ℝ) (wStar : H),
    Module.finrank ℝ H = 1 → 0 < n → BoundedSeparable x y γ wStar →
    ∃ C₀ > 1, ∃ C₁ > 1, ∃ C₂ > 0, ∀ (lam η : ℝ) (w₀ wMin : H),
      0 < lam → lam ≤ 1 / C₀ → 0 < η → η ≤ etaCrit lam / C₁ →
      IsMinOn (regRisk x y lam) Set.univ wMin →
      Tendsto (gd x y lam η w₀) atTop (𝓝 wMin) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℕ,
        C₂ * (1 / (η * lam) * log ((‖w₀‖ + 1) / (ε * lam * log (1 / lam)))) ≤ t →
        regRisk x y lam (gd x y lam η w₀ t) - regRisk x y lam wMin ≤ ε

end LargeStepsizes

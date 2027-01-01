import LargeStepsizes.Basic
import LargeStepsizes.Statements

/-!
# Sanity checks on the definitions

* `gd_succ`: the iterates follow the explicit logistic-regression update, so the gradient in `gd` is
  the intended one and not the default value of `∇` at a point of non-differentiability.
* `hardData_boundedSeparable` (in `Basic`), `hardData_supportVectorsSpan`, `populationSeparable_dirac`:
  Assumptions 1, 3 and 2 are satisfiable.
-/

open Real MeasureTheory
open scoped InnerProductSpace Gradient

namespace LargeStepsizes

/-- The dataset of Theorem 3 also satisfies Assumption 3: both points are support vectors with
positive dual variables `β = (5/14, 9/14) / γ²`. -/
theorem hardData_supportVectorsSpan {γ : ℝ} (h₀ : 0 < γ) :
    SupportVectorsSpan (hardData γ) 1 := by
  have hobj (β : Fin 2 → ℝ) : dualObjective (hardData γ) 1 β =
      -(1 / 2) * ((γ * (β 0 + β 1)) ^ 2 + (9 / 10 * β 0 - 1 / 2 * β 1) ^ 2) + (β 0 + β 1) := by
    simp [dualObjective, hardData, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    ring
  refine ⟨![5 / 14 / γ ^ 2, 9 / 14 / γ ^ 2], ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> positivity
  · intro β _
    simp only [Set.mem_ofPred_eq, hobj]
    have h : -(1 / 2) * ((γ * (5 / 14 / γ ^ 2 + 9 / 14 / γ ^ 2)) ^ 2 +
        (9 / 10 * (5 / 14 / γ ^ 2) - 1 / 2 * (9 / 14 / γ ^ 2)) ^ 2) +
        (5 / 14 / γ ^ 2 + 9 / 14 / γ ^ 2) = 1 / 2 * (1 / γ) ^ 2 := by
      field_simp
      ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h]
    have h' : γ * (β 0 + β 1) * (1 / γ) = β 0 + β 1 := by field_simp
    nlinarith [sq_nonneg (γ * (β 0 + β 1) - 1 / γ), sq_nonneg (9 / 10 * β 0 - 1 / 2 * β 1)]
  · congr 1
    rw [← Set.image_univ]
    congr 1
    ext i
    fin_cases i <;> simp <;> positivity

/-- Assumption 2 is satisfiable: take `x = 1`, `y = 1` almost surely in dimension one. -/
theorem populationSeparable_dirac :
    PopulationSeparable (Measure.dirac ((1 : ℝ), (1 : ℝ))) 1 1 where
  label := by simp [ae_dirac_eq]
  norm_le := by simp [ae_dirac_eq]
  margin_pos := one_pos
  norm_wStar := by simp
  margin := by simp [ae_dirac_eq]

end LargeStepsizes

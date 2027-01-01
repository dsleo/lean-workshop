import LargeStepsizes.EoS
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Step complexities: Corollaries 2 and 5 -/

open Real
open scoped InnerProductSpace

namespace LargeStepsizes

universe u

/-- The arithmetic shared by both corollaries: `a` is the rate, `T` the claimed complexity. -/
lemma complexity {gap : ℕ → ℝ} {a T C₁ C₂ C₃ τ ε : ℝ} (ha : 0 < a) (hT : 1 ≤ T)
    (hC₁ : 1 < C₁) (hC₂ : 1 < C₂) (hC₃ : 1 < C₃) (haT : 1 / a ≤ C₁ * T) (hτ : τ ≤ C₂ * T)
    (h0 : gap 0 ≤ log 2) (hgap : ∀ t : ℕ, τ ≤ t → gap t ≤ C₃ * exp (-(a * (t - τ))))
    (hε : 0 < ε) :
    (ε < 1 → ∃ t : ℕ, t ≤ (4 * (C₂ + C₁ * log C₃ + 1) + C₁) * T * log (1 / ε) ∧ gap t ≤ ε) ∧
      (ε ≤ 1 / 2 → ∀ t : ℕ, (4 * (C₂ + C₁ * log C₃ + 1) + C₁) * T * log (1 / ε) ≤ t →
        gap t ≤ ε) := by
  have hlC : 0 < log C₃ := log_pos hC₃
  have core (h1 : ε ≤ 1) (t : ℕ) (ht : (C₂ + C₁ * log C₃ + C₁ * log (1 / ε)) * T ≤ t) :
      gap t ≤ ε := by
    have hL : 0 ≤ log (1 / ε) := log_nonneg ((one_le_div hε).2 h1)
    have hrest : (log C₃ + log (1 / ε)) * (C₁ * T) ≤ t - τ := by linarith
    have hrest0 : 0 ≤ (log C₃ + log (1 / ε)) * (C₁ * T) := by positivity
    refine (hgap t (by linarith)).trans ?_
    have h2 : log C₃ + log (1 / ε) ≤ a * (t - τ) := by
      rw [← div_le_iff₀' ha, div_eq_mul_one_div]
      exact (mul_le_mul_of_nonneg_left haT (by positivity)).trans hrest
    calc C₃ * exp (-(a * (t - τ))) ≤ C₃ * exp (-(log C₃ + log (1 / ε))) := by gcongr
      _ = ε := by
        rw [← log_mul (by positivity) (by positivity), exp_neg, exp_log (by positivity)]
        field_simp
  have big (h1 : ε ≤ log 2) : (C₂ + C₁ * log C₃ + C₁ * log (1 / ε)) * T + 1 ≤
      (4 * (C₂ + C₁ * log C₃ + 1) + C₁) * T * log (1 / ε) := by
    have hL : 1 / 4 ≤ log (1 / ε) := by
      have := one_sub_inv_le_log_of_pos (show 0 < 1 / ε by positivity)
      rw [one_div ε, inv_inv] at this
      rw [one_div ε]
      linarith [log_two_lt_d9]
    have hK : 0 < C₂ + C₁ * log C₃ + 1 := by positivity
    have := mul_le_mul_of_nonneg_left hL (show 0 ≤ 4 * (C₂ + C₁ * log C₃ + 1) * T by positivity)
    nlinarith
  have hl2 := log_two_lt_d9
  constructor
  · intro h1
    rcases le_or_gt ε (log 2) with h2 | h2
    · have hS : 0 ≤ (C₂ + C₁ * log C₃ + C₁ * log (1 / ε)) * T := by
        have : 0 ≤ log (1 / ε) := log_nonneg ((one_le_div hε).2 h1.le)
        positivity
      exact ⟨⌈(C₂ + C₁ * log C₃ + C₁ * log (1 / ε)) * T⌉₊,
        (Nat.ceil_lt_add_one hS).le.trans (big h2), core h1.le _ (Nat.le_ceil _)⟩
    · refine ⟨0, ?_, h0.trans h2.le⟩
      have : 0 ≤ log (1 / ε) := log_nonneg ((one_le_div hε).2 h1.le)
      push_cast
      positivity
  · intro h1 t ht
    have := log_two_gt_d9
    exact core (by linarith) t (by linarith [big (by linarith)])

lemma gap_zero_le {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n : ℕ} {x : Fin n → H} {y : Fin n → ℝ} {lam η : ℝ} (hn : 0 < n) (hl : 0 < lam) (wMin : H) :
    regRisk x y lam (gd x y lam η 0 0) - regRisk x y lam wMin ≤ log 2 := by
  have h1 : regRisk x y lam (0 : H) = log 2 := by
    rw [← avg_const hn (log 2)]
    simp [regRisk, empRisk, logisticLoss, one_add_one_eq_two]
  have h2 := (empRisk_nonneg (x := x) (y := y) wMin).trans (empRisk_le_regRisk hl.le wMin)
  rw [gd_zero, h1]
  linarith

theorem corollary2 : Corollary2.{u} := by
  intro C₁ hC₁ C₂ hC₂ C₃ hC₃ hthm
  have hlC : 0 < log C₃ := log_pos hC₃
  refine ⟨4 * (C₂ + C₁ * log C₃ + 1) + C₁, by nlinarith [mul_pos (one_pos.trans hC₁) hlC], ?_⟩
  intro H _ _ _ n x y γ wStar lam η ε wMin hn2 h hl hε hlam hηe hmin
  have hγ := h.margin_pos
  have hγ1 := h.margin_le_one
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  have hC0 : 0 < C₁ := by linarith
  have hln0 : 0 < log n := log_pos (by linarith)
  have hη : 0 < η := by rw [hηe]; positivity
  obtain ⟨-, hrate⟩ := hthm H n x y γ wStar lam η wMin hn2 h hl hη hlam hηe.le hmin
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
  have hs0 : 0 < √lam := by positivity
  have hs : √lam ^ 2 = lam := sq_sqrt hl.le
  have hc1 : 1 ≤ √C₁ := one_le_sqrt.2 hC₁.le
  have hc : √C₁ ^ 2 = C₁ := sq_sqrt hC0.le
  rw [sqrt_mul hC0.le] at hηe
  rw [le_div_iff₀ (by positivity)] at hlam
  set T := max (1 / (γ * √lam)) (n / γ ^ 2) with hT
  have hT1 : 1 ≤ T := by
    refine le_trans ?_ (le_max_right _ _)
    rw [one_le_div (by positivity)]; linarith
  have haT : 1 / (lam * η) ≤ C₁ * T := by
    rcases min_choice (γ / (√C₁ * √lam)) (γ ^ 2 / (C₁ * n * lam)) with hm | hm <;>
      rw [hm] at hηe <;> rw [hηe]
    · calc 1 / (lam * (γ / (√C₁ * √lam))) = √C₁ * (1 / (γ * √lam)) := by
            rw [← hs, sqrt_sq hs0.le]; field_simp
        _ ≤ C₁ * T := by
            gcongr
            · nlinarith
            · exact le_max_left _ _
    · calc 1 / (lam * (γ ^ 2 / (C₁ * n * lam))) = C₁ * (n / γ ^ 2) := by field_simp
        _ ≤ C₁ * T := by gcongr; exact le_max_right _ _
  have hηln : log n ≤ η := by
    have hln : log n ≤ n := (log_le_sub_one_of_pos hn0).trans (by linarith)
    rw [hηe]
    refine le_min ?_ ?_ <;> rw [le_div_iff₀ (by positivity)]
    · refine le_of_sq_le_sq ?_ hγ.le
      rw [mul_pow, mul_pow, hc, hs]
      have := mul_le_mul_of_nonneg_left hln (show 0 ≤ C₁ * lam * log n by positivity)
      linarith
    · linarith
  have hτ : tau₁ C₂ γ η n ≤ C₂ * T := by
    rw [tau₁, div_mul_eq_mul_div, mul_div_assoc]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    have hT2 : n ≤ T * γ ^ 2 := (div_le_iff₀ (by positivity)).1 (le_max_right _ _)
    refine max_le ?_ (max_le hT2 ?_)
    · calc η ≤ γ / (√C₁ * √lam) := hηe.trans_le (min_le_left _ _)
        _ ≤ γ / (1 * √lam) := by gcongr
        _ = 1 / (γ * √lam) * γ ^ 2 := by field_simp
        _ ≤ T * γ ^ 2 := by gcongr; exact le_max_left _ _
    · refine le_trans ?_ hT2
      rw [div_le_iff₀ hη]
      gcongr
  exact complexity (gap := fun t ↦ regRisk x y lam (gd x y lam η 0 t) - regRisk x y lam wMin)
    (by positivity) hT1 hC₁ hC₂ hC₃ haT hτ (gap_zero_le (by omega) hl wMin)
    (fun t ht ↦ (hrate t ht).1) hε

theorem corollary5 : Corollary5.{u} := by
  intro C₁ hC₁ C₂ hC₂ C₃ hC₃ hthm
  have hlC : 0 < log C₃ := log_pos hC₃
  refine ⟨4 * (C₂ + C₁ * log C₃ + 1) + C₁, by nlinarith [mul_pos (one_pos.trans hC₁) hlC], ?_⟩
  intro H _ _ _ n x y γ wStar lam η ε wMin hn h hl hε hlam hηe hmin
  have hγ := h.margin_pos
  have hγ1 := h.margin_le_one
  have hC0 : 0 < C₁ := by linarith
  have hη : 0 < η := by rw [hηe]; positivity
  obtain ⟨-, hrate⟩ := hthm H n x y γ wStar lam η wMin hn h hl hη hlam hηe.le hmin
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
  rw [le_div_iff₀ hC0] at hlam
  have hη3 : η ^ 3 * (C₁ * lam) = γ ^ 2 := by
    rw [hηe, ← rpow_natCast, ← rpow_mul (by positivity)]
    norm_num
    field_simp
  have hη1 : 1 ≤ η := by
    by_contra! hlt
    have : η ^ 3 < 1 := pow_lt_one₀ hη.le hlt (by norm_num)
    nlinarith [mul_pos hC0 hl]
  set P := (γ * lam) ^ (2 / 3 : ℝ) with hP
  have hP0 : 0 < P := by positivity
  have hP3 : P ^ 3 = (γ * lam) ^ 2 := by
    rw [hP, ← rpow_natCast, ← rpow_mul (by positivity), ← rpow_natCast]; norm_num
  have hlam1 : lam ≤ 1 := by nlinarith
  have hP1 : P ≤ 1 := rpow_le_one (by positivity) (by nlinarith) (by norm_num)
  have hrateP : P ≤ C₁ * (lam * η) := by
    rw [← pow_le_pow_iff_left₀ hP0.le (by positivity) (show 3 ≠ 0 by norm_num), hP3]
    have e : (C₁ * (lam * η)) ^ 3 = C₁ ^ 2 * (γ * lam) ^ 2 := by
      linear_combination (C₁ ^ 2 * lam ^ 2) * hη3
    rw [e]
    have : 1 ≤ C₁ ^ 2 := one_le_pow₀ hC₁.le
    nlinarith [sq_nonneg (γ * lam)]
  have hτP : η ^ 2 * P ≤ γ ^ 2 := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 3 ≠ 0 by norm_num), mul_pow,
      hP3]
    have e : C₁ ^ 2 * ((η ^ 2) ^ 3 * (γ * lam) ^ 2) = γ ^ 6 := by
      linear_combination (γ ^ 2 * (η ^ 3 * (C₁ * lam) + γ ^ 2)) * hη3
    have h1 : 1 ≤ C₁ ^ 2 := one_le_pow₀ hC₁.le
    have h2 : 0 ≤ (η ^ 2) ^ 3 * (γ * lam) ^ 2 := by positivity
    nlinarith
  have key := complexity (T := 1 / P) (τ := tau₄ C₂ γ η) (a := lam * η)
    (gap := fun t ↦ regRisk x y lam (gd x y lam η 0 t) - regRisk x y lam wMin)
    (by positivity) ((one_le_div hP0).2 hP1) hC₁ hC₂ hC₃
    (by rw [mul_one_div, div_le_div_iff₀ (by positivity) hP0]; linarith)
    (by
      rw [tau₄, max_eq_right (one_le_pow₀ hη1), mul_one_div,
        div_le_div_iff₀ (by positivity) hP0, mul_assoc]
      gcongr)
    (gap_zero_le hn hl wMin)
    (fun t ht ↦ (hrate t ht).1.trans (by
      gcongr
      exact div_le_self (by linarith) hη1)) hε
  have e : (4 * (C₂ + C₁ * log C₃ + 1) + C₁) * (1 / P) * log (1 / ε) =
      (4 * (C₂ + C₁ * log C₃ + 1) + C₁) * (log (1 / ε) / P) := by ring
  rwa [e] at key

end LargeStepsizes

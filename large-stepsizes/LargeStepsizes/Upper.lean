import LargeStepsizes.EoS
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Upper bounds: Theorems 1 and 4, Corollaries 2 and 5

Conditions on the parameters are expressed through `X = γ²/λ`. Logarithms are absorbed by writing
`X` (or `γ²t`) as a power `q ^ k` and using `log (e + q ^ k) ≤ k q`.
-/

open Real
open scoped InnerProductSpace

namespace LargeStepsizes

universe u

/-! ### Numerical facts -/

lemma exp_two_lt : exp 2 < 7.39 := by
  have h : exp 2 = exp 1 ^ 2 := by rw [← exp_natCast_mul]; norm_num
  rw [h]
  have := exp_one_lt_d9
  nlinarith [exp_pos 1]

lemma log_exp_add_pow_le {q : ℝ} {k : ℕ} (hk : 1 ≤ k) (hq : 3 ≤ q) :
    log (exp 1 + q ^ k) ≤ k * q := by
  have h1 : exp 1 ≤ q ^ k := by
    have := exp_one_lt_d9
    have := le_self_pow₀ (show 1 ≤ q by linarith) (show k ≠ 0 by omega)
    linarith
  have hq0 : 0 < q := by linarith
  calc log (exp 1 + q ^ k) ≤ log (2 * q ^ k) := log_le_log (by positivity) (by linarith)
    _ = log 2 + k * log q := by rw [log_mul (by norm_num) (by positivity), log_pow]
    _ ≤ 1 + k * (q - 1) := by
      have := log_two_lt_d9
      have := log_le_sub_one_of_pos hq0
      gcongr
      linarith
    _ ≤ k * q := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith

lemma nat_mul_log_le {n : ℕ} (hn : 2 ≤ n) {Y : ℝ} (hY : 2000 * (n * log n) ≤ Y) :
    n * log (exp 1 + Y) ≤ Y / 100 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2 := log_two_gt_d9
  have hln : log 2 ≤ log n := log_le_log (by norm_num) hn'
  have hY1 : 2000 ≤ Y := by nlinarith
  have he := exp_one_lt_d9
  have h400 : log 400 ≤ 9 * log n := by
    calc log 400 ≤ log (2 ^ 9) := log_le_log (by norm_num) (by norm_num)
      _ = 9 * log 2 := by rw [log_pow]; norm_num
      _ ≤ 9 * log n := by linarith
  have h1 : log (exp 1 + Y) ≤ Y / (200 * n) + 10 * log n := by
    calc log (exp 1 + Y) ≤ log (Y / (200 * n) * 400 * n) :=
          log_le_log (by positivity) (by field_simp; linarith)
      _ = log (Y / (200 * n)) + log 400 + log n := by
          rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by norm_num)]
      _ ≤ Y / (200 * n) + 10 * log n := by
          have := log_le_sub_one_of_pos (show 0 < Y / (200 * n) by positivity)
          linarith
  calc n * log (exp 1 + Y) ≤ n * (Y / (200 * n) + 10 * log n) := by gcongr
    _ = Y / 200 + 10 * (n * log n) := by field_simp
    _ ≤ Y / 100 := by linarith

lemma exists_le_of_avg_le {f : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t) {θ : ℝ}
    (h : (1 / t) * ∑ k ∈ Finset.range t, f k ≤ θ) : ∃ k < t, f k ≤ θ := by
  by_contra! hc
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have : ∑ _k ∈ Finset.range t, θ < ∑ k ∈ Finset.range t, f k :=
    Finset.sum_lt_sum_of_nonempty ⟨0, by simp; omega⟩ fun k hk ↦ hc k (Finset.mem_range.1 hk)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  rw [one_div, inv_mul_le_iff₀ ht'] at h
  linarith

/-! ### From the phase transition to the rates -/

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ}
  {x : Fin n → H} {y : Fin n → ℝ} {γ lam η : ℝ} {wStar wMin : H}

/-- A bound on the iterates that does not depend on the step. -/
lemma BoundedSeparable.norm_gd_le' (h : BoundedSeparable x y γ wStar) (hn : 0 < n)
    (hl : 0 < lam) (hη : 0 < η) (hle : η * lam ≤ 1) (t : ℕ) :
    ‖gd x y lam η 0 t‖ ≤ 4 * ((η + log (exp 1 + γ ^ 2 / lam)) / γ) := by
  have hγ := h.margin_pos
  refine (h.norm_gd_le hn hl hη hle t).trans ?_
  have : logTerm γ lam η t ≤ log (exp 1 + γ ^ 2 / lam) := by
    refine log_le_log (by positivity) ?_
    rw [← mul_one_div (γ ^ 2) lam]
    gcongr
    exact min_le_right _ _
  gcongr

omit [CompleteSpace H] in
/-- Lemma 3 (Bounds on the minimizer), norm part. -/
lemma BoundedSeparable.norm_wMin_le (h : BoundedSeparable x y γ wStar) (hn : 0 < n)
    (hl : 0 < lam) (hX : exp 1 ≤ γ ^ 2 / lam)
    (hmin : IsMinOn (regRisk x y lam) Set.univ wMin) :
    ‖wMin‖ ≤ 2 * (log (γ ^ 2 / lam) / γ) := by
  have hγ := h.margin_pos
  have hq : 1 ≤ log (γ ^ 2 / lam) := (le_log_iff_exp_le (by positivity)).2 hX
  have h1 := isMinOn_iff.1 hmin ((log (γ ^ 2 / lam) / γ) • wStar) (Set.mem_univ _)
  have h2 := h.empRisk_smul_le hn (c := log (γ ^ 2 / lam) / γ) (by positivity)
  rw [mul_div_cancel₀ _ hγ.ne', exp_neg, exp_log (by positivity), inv_div] at h2
  rw [regRisk, regRisk, norm_smul, h.norm_wStar, mul_one, Real.norm_of_nonneg (by positivity)] at h1
  have h3 := empRisk_nonneg (x := x) (y := y) wMin
  set q := log (γ ^ 2 / lam)
  have h4 : lam / 2 * ‖wMin‖ ^ 2 ≤ lam / 2 * (2 / γ ^ 2 + (q / γ) ^ 2) := by
    have : lam / 2 * (2 / γ ^ 2) = lam / γ ^ 2 := by ring
    linarith
  have h5 := le_of_mul_le_mul_left h4 (by positivity)
  have h6 : 1 / γ ^ 2 ≤ (q / γ) ^ 2 := by rw [div_pow]; gcongr; nlinarith
  refine le_of_sq_le_sq ?_ (by positivity)
  have : 2 / γ ^ 2 = 2 * (1 / γ ^ 2) := by ring
  nlinarith

/-- Once `G ≤ 1/(2e²η)` at every step after `τ`, the risk is monotone and both rates hold. -/
lemma BoundedSeparable.rates (h : BoundedSeparable x y γ wStar) (hn : 0 < n)
    (hl : 0 < lam) (hη : 0 < η) (hle : η * lam ≤ 1 / 2) (hX : exp 1 ≤ γ ^ 2 / lam)
    (hmin : IsMinOn (regRisk x y lam) Set.univ wMin)
    (hW : ∀ t, η * lam * ‖gd x y lam η 0 t‖ ≤ 1) {τ B : ℝ}
    (hG : ∀ t : ℕ, τ ≤ t → gradPot x y (gd x y lam η 0 t) ≤ 1 / (2 * exp 2 * η))
    (hB : ∀ t : ℕ, τ ≤ t → regRisk x y lam (gd x y lam η 0 t) ≤ B) (hτ : 0 ≤ τ) :
    (∀ s t : ℕ, τ ≤ s → s ≤ t →
        regRisk x y lam (gd x y lam η 0 t) ≤ regRisk x y lam (gd x y lam η 0 s)) ∧
      ∀ t : ℕ, τ ≤ t →
        regRisk x y lam (gd x y lam η 0 t) - regRisk x y lam wMin ≤
            2 * B * exp (-(lam * η * (t - τ))) ∧
          ‖gd x y lam η 0 t - wMin‖ ≤
            20 * ((η + log (γ ^ 2 / lam)) / γ) * exp (-(lam * η * (t - τ)) / 2) := by
  have hγ := h.margin_pos
  have ha : 0 < η * lam := by positivity
  constructor
  · intro s t hs hst
    induction t, hst using Nat.le_induction with
    | base => exact le_rfl
    | succ t hst ih =>
      rw [gd_step]
      have := h.descent hη hl hle (hW t) (hG t (hs.trans (by exact_mod_cast hst)))
      have : 0 ≤ η / 2 * ‖gradEmp x y (gd x y lam η 0 t) + lam • gd x y lam η 0 t‖ ^ 2 := by
        positivity
      linarith
  · intro t ht
    set s := ⌈τ⌉₊ with hs
    have hτs : τ ≤ s := Nat.le_ceil τ
    have hs1 : (s : ℝ) < τ + 1 := Nat.ceil_lt_add_one hτ
    have hst : s ≤ t := Nat.ceil_le.2 ht
    have hgap (w : H) : 0 ≤ regRisk x y lam w - regRisk x y lam wMin :=
      sub_nonneg.2 (isMinOn_iff.1 hmin w (Set.mem_univ _))
    have key : ∀ k : ℕ, s ≤ k →
        regRisk x y lam (gd x y lam η 0 k) - regRisk x y lam wMin ≤
          exp (-(η * lam * (k - s))) * (regRisk x y lam (gd x y lam η 0 s) - regRisk x y lam wMin) ∧
        ‖gd x y lam η 0 k - wMin‖ ^ 2 ≤
          exp (-(η * lam * (k - s))) * ‖gd x y lam η 0 s - wMin‖ ^ 2 := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        obtain ⟨c₁, c₂⟩ := h.contraction hη hl hle (hW k)
          (hG k (hτs.trans (by exact_mod_cast hk))) hmin
        have e : exp (-(η * lam * ((k + 1 : ℕ) - s))) =
            exp (-(η * lam)) * exp (-(η * lam * (k - s))) := by
          rw [← exp_add]; push_cast; ring_nf
        have hexp : 1 - η * lam ≤ exp (-(η * lam)) := by
          linarith [add_one_le_exp (-(η * lam))]
        simp only [gd_step, e, mul_assoc (exp (-(η * lam)))]
        exact ⟨c₁.trans (mul_le_mul hexp ih.1 (hgap _) (exp_pos _).le),
          c₂.trans (mul_le_mul hexp ih.2 (sq_nonneg _) (exp_pos _).le)⟩
    obtain ⟨k₁, k₂⟩ := key t hst
    -- rounding `τ` up to an integer costs at most a factor `exp (ηλ) ≤ 2`
    have hround : exp (-(η * lam * (t - s))) ≤ exp (1 / 2) * exp (-(lam * η * (t - τ))) := by
      rw [← exp_add]
      refine exp_le_exp.2 ?_
      nlinarith
    have hsqrt2 : exp (1 / 2) ≤ 2 := by
      have h1 : exp (1 / 2) ^ 2 = exp 1 := by rw [← exp_natCast_mul]; norm_num
      have := exp_one_lt_d9
      exact le_of_sq_le_sq (by rw [h1]; linarith) (by norm_num)
    have hround2 : exp (-(η * lam * (t - s))) ≤ 2 * exp (-(lam * η * (t - τ))) :=
      hround.trans (by gcongr)
    constructor
    · have hBs := hB s hτs
      have h0 : 0 ≤ regRisk x y lam wMin :=
        (empRisk_nonneg (x := x) (y := y) wMin).trans (empRisk_le_regRisk hl.le wMin)
      have hB0 : 0 ≤ B := h0.trans ((sub_nonneg.1 (hgap _)).trans hBs)
      calc _ ≤ _ := k₁
        _ ≤ (2 * exp (-(lam * η * (t - τ)))) * B :=
          mul_le_mul hround2 (by linarith) (hgap _) (by positivity)
        _ = _ := by ring
    · have hq : 1 ≤ log (γ ^ 2 / lam) := (le_log_iff_exp_le (by positivity)).2 hX
      have hℓ : log (exp 1 + γ ^ 2 / lam) ≤ 2 * log (γ ^ 2 / lam) := by
        have hX0 : 0 < γ ^ 2 / lam := by positivity
        calc _ ≤ log (2 * (γ ^ 2 / lam)) := log_le_log (by positivity) (by linarith)
          _ = log 2 + log (γ ^ 2 / lam) := log_mul (by norm_num) hX0.ne'
          _ ≤ _ := by linarith [log_two_lt_d9]
      set q := log (γ ^ 2 / lam)
      have hD : ‖gd x y lam η 0 s - wMin‖ ≤ 10 * ((η + q) / γ) := by
        have h1 := h.norm_gd_le' hn hl hη (by linarith) s
        have h2 := h.norm_wMin_le hn hl hX hmin
        have h3 := norm_sub_le (gd x y lam η 0 s) wMin
        have h4 : 4 * ((η + log (exp 1 + γ ^ 2 / lam)) / γ) ≤ 4 * ((η + 2 * q) / γ) := by gcongr
        have h5 : 4 * ((η + 2 * q) / γ) + 2 * (q / γ) ≤ 10 * ((η + q) / γ) := by
          rw [← sub_nonneg]
          have : 10 * ((η + q) / γ) - (4 * ((η + 2 * q) / γ) + 2 * (q / γ)) = 6 * η / γ := by ring
          rw [this]; positivity
        linarith
      refine le_of_sq_le_sq ?_ (by positivity)
      have e : exp (-(lam * η * (t - τ)) / 2) ^ 2 = exp (-(lam * η * (t - τ))) := by
        rw [← exp_natCast_mul]; push_cast; ring_nf
      rw [mul_pow, e]
      calc _ ≤ _ := k₂
        _ ≤ (2 * exp (-(lam * η * (t - τ)))) * (10 * ((η + q) / γ)) ^ 2 := by gcongr
        _ ≤ _ := by
          have : 0 ≤ ((η + q) / γ) ^ 2 * exp (-(lam * η * (t - τ))) := by positivity
          nlinarith

end

/-! ### Theorem 4 -/

theorem theorem4With : Theorem4With.{u} (4000 ^ 3) (11000 ^ 2) 20 := by
  intro H _ _ _ n x y γ wStar lam η wMin hn h hl hη hlam hηle hmin
  have hγ := h.margin_pos
  have hγ1 := h.margin_le_one
  have he := exp_two_lt
  have he0 := exp_pos 2
  -- `γ²/λ = r³`, `r ≥ 4000`, `η ≤ r / 4000`
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 3 = γ ^ 2 / lam := by
    refine ⟨(γ ^ 2 / lam) ^ (1 / 3 : ℝ), by positivity, ?_⟩
    rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
  have hrγ : r ^ 3 * lam = γ ^ 2 := by rw [hr]; field_simp
  have hr1 : 4000 ≤ r := by
    rw [← pow_le_pow_iff_left₀ (by norm_num) hr0.le (show 3 ≠ 0 by norm_num), hr,
      le_div_iff₀ hl]
    rw [le_div_iff₀ (by norm_num)] at hlam
    linarith
  have hηr : η ≤ r / 4000 := by
    rw [← pow_le_pow_iff_left₀ hη.le (by positivity) (show 3 ≠ 0 by norm_num), div_pow, hr]
    calc η ^ 3 ≤ ((γ ^ 2 / (4000 ^ 3 * lam)) ^ (1 / 3 : ℝ)) ^ 3 := by gcongr
      _ = γ ^ 2 / (4000 ^ 3 * lam) := by
        rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
      _ = _ := by field_simp
  have hℓ : log (exp 1 + γ ^ 2 / lam) ≤ 3 * r := by
    rw [← hr]; exact_mod_cast log_exp_add_pow_le (k := 3) (by norm_num) (by linarith)
  have hℓ0 : 0 ≤ log (exp 1 + γ ^ 2 / lam) :=
    log_nonneg (by linarith [add_one_le_exp (1 : ℝ), show 0 < γ ^ 2 / lam by positivity])
  have hlam' : lam ≤ 1 / r ^ 3 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hr3 : r * r ≤ r ^ 3 := by nlinarith [mul_pos hr0 hr0]
  have hle : η * lam ≤ 1 / 2 := by
    calc η * lam ≤ r / 4000 * (1 / r ^ 3) := by gcongr
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hM (t : ℕ) : γ * ‖gd x y lam η 0 t‖ ≤ 13 * r := by
    have := mul_le_mul_of_nonneg_left (h.norm_gd_le' hn hl hη (by linarith) t) hγ.le
    rw [mul_left_comm, mul_div_cancel₀ _ hγ.ne'] at this
    linarith
  have hW (t : ℕ) : η * lam * ‖gd x y lam η 0 t‖ ≤ 1 := by
    have h1 : r ^ 3 * (η * lam * ‖gd x y lam η 0 t‖) = η * γ * (γ * ‖gd x y lam η 0 t‖) := by
      linear_combination (η * ‖gd x y lam η 0 t‖) * hrγ
    have h2 : η * γ * (γ * ‖gd x y lam η 0 t‖) ≤ r / 4000 * 1 * (13 * r) :=
      mul_le_mul (mul_le_mul hηr hγ1 hγ.le (by positivity)) (hM t) (by positivity) (by positivity)
    refine le_of_mul_le_mul_left ?_ (show 0 < r ^ 3 by positivity)
    nlinarith
  have hreg (t : ℕ) : lam / 2 * ‖gd x y lam η 0 t‖ ^ 2 ≤ 1 / (4 * exp 2 * η) := by
    have h1 : r ^ 3 * (lam / 2 * ‖gd x y lam η 0 t‖ ^ 2) = (γ * ‖gd x y lam η 0 t‖) ^ 2 / 2 := by
      linear_combination (‖gd x y lam η 0 t‖ ^ 2 / 2) * hrγ
    have h2 : (γ * ‖gd x y lam η 0 t‖) ^ 2 ≤ (13 * r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hM t) 2
    rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ (show 0 < r ^ 3 by positivity)
    have h3 : r ^ 3 * (lam / 2 * ‖gd x y lam η 0 t‖ ^ 2 * (4 * exp 2 * η)) ≤
        (13 * r) ^ 2 / 2 * (4 * 7.39 * (r / 4000)) := by
      rw [← mul_assoc, h1]; gcongr
    have : 0 < r ^ 3 := by positivity
    nlinarith
  -- the phase transition
  have hsmall (t : ℕ) (ht : tau₄ (11000 ^ 2) γ η ≤ t) :
      regRisk x y lam (gd x y lam η 0 t) ≤ 1 / (2 * exp 2 * η) := by
    have hv : 11000 ^ 2 * max 1 (η ^ 2) ≤ γ ^ 2 * t := by
      rw [tau₄, div_le_iff₀ (by positivity)] at ht; linarith
    have hv1 : 11000 ^ 2 ≤ γ ^ 2 * t := by nlinarith [le_max_left 1 (η ^ 2)]
    have hv2 : 11000 ^ 2 * η ^ 2 ≤ γ ^ 2 * t := by nlinarith [le_max_right 1 (η ^ 2)]
    have ht1 : 1 ≤ t := by
      by_contra! h0
      obtain rfl : t = 0 := by omega
      norm_num at hv1
    have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
    have hbound : 10 * ((η ^ 2 + log (exp 1 + γ ^ 2 * min (η * t) (1 / lam)) ^ 2) /
        (γ ^ 2 * min (η * t) (1 / lam))) ≤ 1 / (4 * exp 2 * η) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      rcases min_choice (η * t) (1 / lam) with hm | hm <;> rw [hm]
      · -- `γ²t = q⁴`
        set v := γ ^ 2 * t
        obtain ⟨q, hq0, hq⟩ : ∃ q : ℝ, 0 < q ∧ q ^ 4 = v :=
          ⟨√√v, by positivity, by
            rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_sqrt (by positivity),
              sq_sqrt (by positivity)]⟩
        have hq2 : 11000 ≤ q ^ 2 :=
          le_of_sq_le_sq (by rw [← pow_mul]; norm_num [hq]; linarith) (by positivity)
        have hq3 : 3 ≤ q := le_of_sq_le_sq (by linarith) hq0.le
        have hηq : η ≤ q ^ 2 :=
          le_of_sq_le_sq (by rw [← pow_mul]; norm_num [hq]; nlinarith [sq_nonneg η])
            (by positivity)
        have hA : log (exp 1 + γ ^ 2 * (η * t)) ≤ 6 * q := by
          refine le_trans (log_le_log (by positivity) ?_)
            (by exact_mod_cast log_exp_add_pow_le (k := 6) (by norm_num) hq3)
          have : γ ^ 2 * (η * t) = η * q ^ 4 := by rw [hq]; ring
          rw [this, show q ^ 6 = q ^ 2 * q ^ 4 by ring]
          gcongr
        have hA0 : 0 ≤ log (exp 1 + γ ^ 2 * (η * t)) :=
          log_nonneg (by linarith [add_one_le_exp (1 : ℝ), show 0 < γ ^ 2 * (η * t) by positivity])
        have hA2 : log (exp 1 + γ ^ 2 * (η * t)) ^ 2 ≤ 36 * q ^ 2 := by nlinarith
        have h1 : 10 * (η ^ 2 + log (exp 1 + γ ^ 2 * (η * t)) ^ 2) * (4 * exp 2) ≤ v := by
          calc _ ≤ 10 * (v / 11000 ^ 2 + 36 * q ^ 2) * (4 * 7.39) := by
                gcongr; rw [le_div_iff₀ (by norm_num)]; linarith
            _ ≤ v := by nlinarith [mul_le_mul_of_nonneg_right hq2 (sq_nonneg q)]
        calc _ = (10 * (η ^ 2 + log (exp 1 + γ ^ 2 * (η * t)) ^ 2) * (4 * exp 2)) * η := by ring
          _ ≤ v * η := by gcongr
          _ = _ := by simp only [v]; ring
      · rw [mul_one_div]
        calc _ ≤ 10 * ((r / 4000) ^ 2 + (3 * r) ^ 2) * (4 * 7.39 * (r / 4000)) := by gcongr
          _ ≤ r ^ 3 := by
            have : 0 < r ^ 3 := by positivity
            nlinarith
          _ = _ := hr
    obtain ⟨s, hst, hs⟩ := exists_le_of_avg_le ht1
      ((lemma1 H n x y γ wStar lam η hn h hl hη hle t ht1).1.trans hbound)
    have hs' : regRisk x y lam (gd x y lam η 0 s) ≤ 1 / (2 * exp 2 * η) := by
      have : 1 / (2 * exp 2 * η) = 1 / (4 * exp 2 * η) + 1 / (4 * exp 2 * η) := by
        field_simp; norm_num
      rw [this]
      exact add_le_add hs (hreg s)
    clear ht hv hv1 hv2 ht1 ht0 hbound
    induction t, hst.le using Nat.le_induction with
    | base => exact hs'
    | succ t hst' ih =>
      rcases hst'.eq_or_lt with rfl | hlt
      · have ih := hs'
        rw [gd_step]
        have := h.descent hη hl hle (hW s)
          ((gradPot_le_empRisk _).trans ((empRisk_le_regRisk hl.le _).trans ih))
        have : 0 ≤ η / 2 * ‖gradEmp x y (gd x y lam η 0 s) + lam • gd x y lam η 0 s‖ ^ 2 := by
          positivity
        linarith
      · have ih := ih hlt
        rw [gd_step]
        have := h.descent hη hl hle (hW t)
          ((gradPot_le_empRisk _).trans ((empRisk_le_regRisk hl.le _).trans ih))
        have : 0 ≤ η / 2 * ‖gradEmp x y (gd x y lam η 0 t) + lam • gd x y lam η 0 t‖ ^ 2 := by
          positivity
        linarith
  have hX : exp 1 ≤ γ ^ 2 / lam := by
    rw [← hr]
    have := exp_one_lt_d9
    nlinarith
  obtain ⟨m, k⟩ := h.rates hn hl hη hle hX hmin hW
    (fun t ht ↦ (gradPot_le_empRisk _).trans ((empRisk_le_regRisk hl.le _).trans (hsmall t ht)))
    hsmall (by unfold tau₄; positivity)
  refine ⟨m, fun t ht ↦ ⟨(k t ht).1.trans ?_, (k t ht).2⟩⟩
  gcongr
  rw [mul_one_div, div_le_div_iff₀ (by positivity) hη]
  nlinarith [add_one_le_exp (2 : ℝ)]

theorem theorem4 : Theorem4.{u} :=
  ⟨4000 ^ 3, by norm_num, 11000 ^ 2, by norm_num, 20, by norm_num, theorem4With⟩

end LargeStepsizes

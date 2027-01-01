import LargeStepsizes.Upper

/-! # Theorem 1: convergence under small regularization -/

open Real
open scoped InnerProductSpace

namespace LargeStepsizes

universe u

/-- Small average loss means that every point is correctly classified. -/
lemma margin_nonneg_of_empRisk {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
    {x : Fin n → H} {y : Fin n → ℝ} {w : H} (hn : 0 < n) (hw : empRisk x y w ≤ log 2 / n)
    (i : Fin n) : 0 ≤ y i * ⟪x i, w⟫_ℝ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [empRisk, one_div, inv_mul_eq_div, div_le_div_iff_of_pos_right hn'] at hw
  have h1 := (Finset.single_le_sum (fun j _ ↦ logisticLoss_nonneg (y j * ⟪x j, w⟫_ℝ))
    (Finset.mem_univ i)).trans hw
  rw [logisticLoss, log_le_log_iff (by positivity) (by norm_num)] at h1
  have h2 : exp (-(y i * ⟪x i, w⟫_ℝ)) ≤ exp 0 := by rw [exp_zero]; linarith
  linarith [exp_le_exp.1 h2]

lemma margin_nonneg_of_gradPot {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
    {x : Fin n → H} {y : Fin n → ℝ} {w : H} (hn : 0 < n) (hw : gradPot x y w ≤ 1 / 2 / n)
    (i : Fin n) : 0 ≤ y i * ⟪x i, w⟫_ℝ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [gradPot, one_div (n : ℝ), inv_mul_eq_div, div_le_div_iff_of_pos_right hn'] at hw
  have h1 := (Finset.single_le_sum
    (fun j _ ↦ (by positivity : 0 ≤ 1 / (1 + exp (y j * ⟪x j, w⟫_ℝ)))) (Finset.mem_univ i)).trans hw
  rw [div_le_div_iff₀ (by positivity) (by norm_num)] at h1
  have h2 : exp 0 ≤ exp (y i * ⟪x i, w⟫_ℝ) := by rw [exp_zero]; linarith
  exact exp_le_exp.1 h2

/-- The descent inequality for the unregularized risk (first half of Lemma 13). -/
lemma BoundedSeparable.empRisk_step {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} {x : Fin n → H} {y : Fin n → ℝ} {γ lam η : ℝ} {wStar w : H}
    (h : BoundedSeparable x y γ wStar) (hη : 0 < η) (hl : 0 < lam)
    (hW : η * lam * ‖w‖ ≤ 1) (hG : gradPot x y w ≤ 1 / (2 * exp 2 * η)) :
    empRisk x y (w - η • (gradEmp x y w + lam • w)) ≤
      empRisk x y w + η / 2 * ((lam * ‖w‖) ^ 2 - ‖gradEmp x y w‖ ^ 2) := by
  have key := h.empRisk_add_le w (-(η • (gradEmp x y w + lam • w)))
    fun s hs ↦ h.gradPot_segment hη hl hW hG hs
  rw [← sub_eq_add_neg, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, inner_add_right, real_inner_self_eq_norm_sq] at key
  have e₁ := norm_add_sq_real (gradEmp x y w) (lam • w)
  have e₂ : 1 / (2 * η) / 2 * (η ^ 2 * ‖gradEmp x y w + lam • w‖ ^ 2) =
      η / 4 * ‖gradEmp x y w + lam • w‖ ^ 2 := by field_simp; ring
  have hn1 : ‖lam • w‖ = lam * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hl.le]
  rw [hn1] at e₁
  have hD : 0 ≤ η * ‖gradEmp x y w + lam • w‖ ^ 2 := by positivity
  have e₃ : η * ‖gradEmp x y w + lam • w‖ ^ 2 = η * ‖gradEmp x y w‖ ^ 2 +
      2 * (η * ⟪gradEmp x y w, lam • w⟫_ℝ) + η * (lam * ‖w‖) ^ 2 := by rw [e₁]; ring
  rw [e₂] at key
  linarith

/-- The second case of Lemma 13: a gradient dominated by the regularizer means a small risk. -/
lemma BoundedSeparable.empRisk_step_mul_le {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {x : Fin n → H} {y : Fin n → ℝ} {γ lam η : ℝ} {wStar w : H}
    (h : BoundedSeparable x y γ wStar) (hη : 0 < η) (hl : 0 < lam)
    (hW : η * lam * ‖w‖ ≤ 1) (hG : gradPot x y w ≤ 1 / (2 * exp 2 * η))
    (hcl : empRisk x y w ≤ 2 * gradPot x y w) (hc : ‖gradEmp x y w‖ < lam * ‖w‖) :
    empRisk x y (w - η • (gradEmp x y w + lam • w)) * γ ≤ 3 * (lam * ‖w‖) := by
  have hγ := h.margin_pos
  have step := h.empRisk_step hη hl hW hG
  have hgp := h.gradPot_le_norm w
  set W := lam * ‖w‖ with hWdef
  have hW0 : 0 ≤ W := by positivity
  have hW' : η * W ≤ 1 := by rw [hWdef]; linarith
  have a₂ : η / 2 * (W ^ 2 - ‖gradEmp x y w‖ ^ 2) ≤ W / 2 := by
    have : 0 ≤ η * ‖gradEmp x y w‖ ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right hW' hW0
    linarith
  have a₃ := mul_le_mul_of_nonneg_right (step.trans (add_le_add_right a₂ _)) hγ.le
  have a₄ := mul_le_mul_of_nonneg_right hcl hγ.le
  have a₅ : W / 2 * γ ≤ W / 2 * 1 := by gcongr; exact h.margin_le_one
  linarith

/-- The estimate of Lemma 14 that uses `t ≥ τ`; here `v = γ²t`. -/
lemma phase_bound {n : ℕ} (hn2 : 2 ≤ n) {η v : ℝ} (hη : 0 < η) (hv1 : 20 ^ 4 * η ≤ v)
    (hv2 : 20 ^ 4 * n ≤ v) (hv3 : 20 ^ 4 * (n * log n) ≤ η * v) :
    11 * (η + log (exp 1 + η * v)) / (η * v) ≤
      min (1 / (4 * exp 2 * η)) (log 2 / (2 * n)) := by
  have he := exp_two_lt
  have he0 := exp_pos 2
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  have hl2 := log_two_gt_d9
  have hv0 : 0 < v := by linarith
  obtain ⟨p, hp0, hp⟩ : ∃ p : ℝ, 0 < p ∧ p ^ 4 = v :=
    ⟨√√v, by positivity, by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_sqrt (by positivity),
        sq_sqrt (by positivity)]⟩
  have hp1 : 20 ≤ p := by
    rw [← pow_le_pow_iff_left₀ (by norm_num) hp0.le (show 4 ≠ 0 by norm_num), hp]
    linarith
  have hA : log (exp 1 + η * v) ≤ 8 * p := by
    refine le_trans (log_le_log (by positivity) ?_)
      (by exact_mod_cast log_exp_add_pow_le (k := 8) (by norm_num) (by linarith))
    rw [show p ^ 8 = p ^ 4 * p ^ 4 by ring, hp]
    gcongr; linarith
  have hηv : 0 < η * v := by positivity
  have hA0 : 0 ≤ log (exp 1 + η * v) := log_nonneg (by linarith [add_one_le_exp (1 : ℝ)])
  have hAn : n * log (exp 1 + η * v) ≤ η * v / 100 :=
    nat_mul_log_le hn2 (by linarith [show 0 ≤ n * log n by positivity])
  have hpv : 8000 * p ≤ v := by
    have : (20 : ℝ) ^ 3 ≤ p ^ 3 := by gcongr
    calc 8000 * p ≤ p ^ 3 * p := by gcongr; linarith
      _ = v := by rw [← hp]; ring
  refine le_min ?_ ?_ <;> rw [div_le_div_iff₀ (by positivity) (by positivity)]
  · calc _ = (44 * exp 2 * (η + log (exp 1 + η * v))) * η := by ring
      _ ≤ (44 * 7.39 * (v / 20 ^ 4 + 8 * p)) * η := by gcongr; linarith
      _ ≤ v * η := by gcongr; linarith
      _ = 1 * (η * v) := by ring
  · have h1 : η * (20 ^ 4 * n) ≤ η * v := by gcongr
    have h2 := mul_le_mul_of_nonneg_right hl2.le (mul_pos hη hv0).le
    linarith

/-- The consequences of the assumptions on `λ` and `η` that the proof uses, in terms of `X = γ²/λ`
and `ℓ = log (e + X)`. -/
lemma small_params {n : ℕ} {γ lam η : ℝ} (hn2 : 2 ≤ n) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hl : 0 < lam)
    (hη : 0 < η) (hlam : lam ≤ γ ^ 2 / (20 ^ 4 * n * log n))
    (hηle : η ≤ min (γ / √(20 ^ 4 * lam)) (γ ^ 2 / (20 ^ 4 * n * lam))) :
    20 ^ 4 * (n * η) ≤ γ ^ 2 / lam ∧ 20 ^ 4 ≤ γ ^ 2 / lam ∧ η * lam ≤ 1 / 2 ∧
      n * log (exp 1 + γ ^ 2 / lam) ≤ γ ^ 2 / lam / 100 ∧
      η * (η + log (exp 1 + γ ^ 2 / lam)) ≤ γ ^ 2 / lam / 1000 ∧
      (η + log (exp 1 + γ ^ 2 / lam)) ^ 2 ≤ γ ^ 2 / lam / 8 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  have hl2 := log_two_gt_d9
  have hln : log 2 ≤ log n := log_le_log (by norm_num) hn'
  have hln0 : 0 < log n := by linarith
  set X := γ ^ 2 / lam with hXdef
  have hX0 : 0 < X := by positivity
  have hXγ : X * lam = γ ^ 2 := by rw [hXdef]; field_simp
  have hX1 : 20 ^ 4 * (n * log n) ≤ X := by
    rw [le_div_iff₀ (by positivity)] at hlam ⊢
    linarith
  have hX2 : 20 ^ 4 * η ^ 2 ≤ X := by
    have h1 := hηle.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : (η * √(20 ^ 4 * lam)) ^ 2 ≤ γ ^ 2 := by gcongr
    rw [mul_pow, sq_sqrt (by positivity)] at h2
    rw [hXdef, le_div_iff₀ hl]
    linarith
  have hX3 : 20 ^ 4 * (n * η) ≤ X := by
    have h1 := hηle.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1 ⊢
    linarith
  have hnln : 1 ≤ n * log n := by nlinarith
  obtain ⟨q, hq0, hq⟩ : ∃ q : ℝ, 0 < q ∧ q ^ 4 = X :=
    ⟨√√X, by positivity, by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_sqrt (by positivity),
        sq_sqrt (by positivity)]⟩
  have hq1 : 20 ≤ q := by
    rw [← pow_le_pow_iff_left₀ (by norm_num) hq0.le (show 4 ≠ 0 by norm_num), hq]
    linarith
  have hηq : η ≤ q ^ 2 / 400 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, ← pow_mul, show 2 * 2 = 4 by norm_num, hq]
    linarith
  set ℓ := log (exp 1 + X) with hℓdef
  have hℓ : ℓ ≤ 4 * q := by
    rw [hℓdef, ← hq]; exact_mod_cast log_exp_add_pow_le (k := 4) (by norm_num) (by linarith)
  have hℓ0 : 0 ≤ ℓ := log_nonneg (by linarith [add_one_le_exp (1 : ℝ)])
  have hℓn : n * ℓ ≤ X / 100 := nat_mul_log_le hn2 (by linarith)
  have hq3 : 20 * q ^ 3 ≤ X := by rw [← hq]; nlinarith [pow_pos hq0 3]
  have hq2 : 400 * q ^ 2 ≤ X := by
    rw [← hq, show q ^ 4 = q ^ 2 * q ^ 2 by ring]
    gcongr; nlinarith
  have hηℓ : η * (η + ℓ) ≤ X / 1000 := by
    have : η * ℓ ≤ q ^ 2 / 400 * (4 * q) := by gcongr
    nlinarith
  have hsq : (η + ℓ) ^ 2 ≤ X / 8 := by
    have : ℓ ^ 2 ≤ (4 * q) ^ 2 := by gcongr
    nlinarith [sq_nonneg (η - ℓ)]
  have hle : η * lam ≤ 1 / 2 := by
    refine le_of_mul_le_mul_left ?_ hX0
    have h1 : X * (η * lam) = η * γ ^ 2 := by linear_combination η * hXγ
    have h2 : η * γ ^ 2 ≤ η * 1 := by gcongr; nlinarith
    nlinarith
  exact ⟨hX3, by linarith, hle, hℓn, hηℓ, hsq⟩

/-- The threshold is above every multiple of `(η + ℓ) / X` that occurs. -/
lemma threshold_bound {n : ℕ} (hn : 0 < n) {η ℓ X : ℝ} (hη : 0 < η) (hX0 : 0 < X)
    (h₁ : 20 ^ 4 * (n * η) ≤ X) (h₂ : n * ℓ ≤ X / 100) (h₃ : η * (η + ℓ) ≤ X / 1000) :
    12 * (η + ℓ) / X ≤ min (1 / (2 * exp 2 * η)) (log 2 / n) ∧
      11 * (η + ℓ) / X ≤ min (1 / (4 * exp 2 * η)) (log 2 / (2 * n)) := by
  have he := exp_two_lt
  have he0 := exp_pos 2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hl2 := mul_le_mul_of_nonneg_right log_two_gt_d9.le hX0.le
  constructor <;> refine le_min ?_ ?_ <;> rw [div_le_div_iff₀ hX0 (by positivity)]
  · calc 12 * (η + ℓ) * (2 * exp 2 * η) = 24 * exp 2 * (η * (η + ℓ)) := by ring
      _ ≤ 24 * exp 2 * (X / 1000) := by gcongr
      _ ≤ 24 * 7.39 * (X / 1000) := by gcongr
      _ ≤ 1 * X := by linarith
  · linarith
  · calc 11 * (η + ℓ) * (4 * exp 2 * η) = 44 * exp 2 * (η * (η + ℓ)) := by ring
      _ ≤ 44 * exp 2 * (X / 1000) := by gcongr
      _ ≤ 44 * 7.39 * (X / 1000) := by gcongr
      _ ≤ 1 * X := by linarith
  · linarith

theorem theorem1With : Theorem1With.{u} (20 ^ 4) (20 ^ 4) 20 := by
  intro H _ _ _ n x y γ wStar lam η wMin hn2 h hl hη hlam hηle hmin
  have hγ := h.margin_pos
  have hγ1 := h.margin_le_one
  have hn : 0 < n := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hX3, hX1, hle, hℓn, hηℓ, hsq⟩ := small_params hn2 hγ hγ1 hl hη hlam hηle
  clear hlam hηle
  set X := γ ^ 2 / lam with hXdef
  have hX0 : 0 < X := by positivity
  have hXγ : X * lam = γ ^ 2 := by rw [hXdef]; field_simp
  set ℓ := log (exp 1 + X) with hℓdef
  obtain ⟨hthr, hthr'⟩ := threshold_bound hn hη hX0 hX3 hℓn hηℓ
  have hM (t : ℕ) : γ * ‖gd x y lam η 0 t‖ ≤ 4 * (η + ℓ) := by
    have := mul_le_mul_of_nonneg_left (h.norm_gd_le' hn hl hη (by linarith) t) hγ.le
    rwa [mul_left_comm, mul_div_cancel₀ _ hγ.ne'] at this
  have hW (t : ℕ) : η * lam * ‖gd x y lam η 0 t‖ ≤ 1 := by
    refine le_of_mul_le_mul_left ?_ hX0
    have h1 : X * (η * lam * ‖gd x y lam η 0 t‖) = η * γ * (γ * ‖gd x y lam η 0 t‖) := by
      linear_combination (η * ‖gd x y lam η 0 t‖) * hXγ
    have h2 : η * γ * (γ * ‖gd x y lam η 0 t‖) ≤ η * 1 * (4 * (η + ℓ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hγ1 hη.le) (hM t) (by positivity) (by positivity)
    linarith
  set θ := min (1 / (2 * exp 2 * η)) (log 2 / n) with hθdef
  have hθ0 : 0 < θ := by positivity
  -- Lemma 13: the threshold is never left
  have hstay (t : ℕ) (ht : empRisk x y (gd x y lam η 0 t) ≤ θ) :
      empRisk x y (gd x y lam η 0 (t + 1)) ≤ θ := by
    rw [gd_step]
    have hWt := hW t
    have hMt := hM t
    set w := gd x y lam η 0 t
    have hG : gradPot x y w ≤ 1 / (2 * exp 2 * η) :=
      (gradPot_le_empRisk w).trans (ht.trans (min_le_left _ _))
    have step := h.empRisk_step hη hl hWt hG
    rcases le_or_gt (lam * ‖w‖) ‖gradEmp x y w‖ with hc | hc
    · have : (lam * ‖w‖) ^ 2 ≤ ‖gradEmp x y w‖ ^ 2 := by gcongr
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ η / 2 by positivity) (sub_nonpos.2 this)
      linarith
    · have hcl := empRisk_le_two_gradPot
        (margin_nonneg_of_empRisk hn (ht.trans (min_le_right _ _)))
      refine le_trans ?_ hthr
      rw [le_div_iff₀ hX0]
      have a₃ := h.empRisk_step_mul_le hη hl hWt hG hcl hc
      -- multiply by `γ`, using `X λ = γ²`
      refine le_of_mul_le_mul_left ?_ hγ
      have a₄ := mul_le_mul_of_nonneg_left a₃ hX0.le
      have a₅ : X * (3 * (lam * ‖w‖)) = 3 * γ * (γ * ‖w‖) := by
        linear_combination (3 * ‖w‖) * hXγ
      have a₆ : 3 * γ * (γ * ‖w‖) ≤ 3 * γ * (4 * (η + ℓ)) :=
        mul_le_mul_of_nonneg_left hMt (by positivity)
      linarith
  -- Lemma 14: the threshold is reached
  have hphase (t : ℕ) (ht : tau₁ (20 ^ 4) γ η n ≤ t) : empRisk x y (gd x y lam η 0 t) ≤ θ := by
    have hv : 20 ^ 4 * max η (max n (n * log n / η)) ≤ γ ^ 2 * t := by
      rw [tau₁, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at ht; linarith
    set v := γ ^ 2 * t with hvdef
    have hv1 : 20 ^ 4 * η ≤ v := le_trans (by gcongr; exact le_max_left _ _) hv
    have hv2 : 20 ^ 4 * n ≤ v :=
      le_trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _)) hv
    have hv3 : 20 ^ 4 * (n * log n) ≤ η * v := by
      have : 20 ^ 4 * (n * log n / η) ≤ v :=
        le_trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _)) hv
      calc 20 ^ 4 * (n * log n) = η * (20 ^ 4 * (n * log n / η)) := by field_simp
        _ ≤ η * v := by gcongr
    have hv0 : 0 < v := by linarith
    have ht1 : 1 ≤ t := by
      by_contra! h0
      obtain rfl : t = 0 := by omega
      simp [hvdef] at hv0
    have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
    have hbound : 11 * ((η + logTerm γ lam η t) / (γ ^ 2 * min (η * t) (1 / lam))) ≤ θ / 2 := by
      have e : θ / 2 = min (1 / (4 * exp 2 * η)) (log 2 / (2 * n)) := by
        rw [hθdef, ← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1 <;> field_simp
        norm_num
      rw [e, logTerm, mul_div_assoc']
      rcases min_choice (η * t) (1 / lam) with hm | hm <;> rw [hm]
      · have ez : γ ^ 2 * (η * t) = η * v := by rw [hvdef]; ring
        rw [ez]
        exact phase_bound hn2 hη hv1 hv2 hv3
      · rw [mul_one_div, ← hXdef]
        exact hthr'
    obtain ⟨s, hst, hs⟩ := exists_le_of_avg_le ht1
      ((h.avg_gradPot_le hn hl hη (by linarith) ht1).trans hbound)
    have hs' : empRisk x y (gd x y lam η 0 s) ≤ θ := by
      refine (empRisk_le_two_gradPot (margin_nonneg_of_gradPot hn (hs.trans ?_))).trans
        (by linarith)
      have h1 : θ ≤ log 2 / n := min_le_right _ _
      have h2 : log 2 / n ≤ 1 / n := by gcongr; linarith [log_two_lt_d9]
      have h3 : 1 / 2 / (n : ℝ) = 1 / n / 2 := by ring
      linarith
    exact Nat.le_induction hs' (fun k _ hk ↦ hstay k hk) t hst.le
  have hXe : exp 1 ≤ X := by linarith [exp_one_lt_d9]
  obtain ⟨m, k⟩ := h.rates (B := 2) hn hl hη hle hXe hmin hW
    (fun t ht ↦ (gradPot_le_empRisk _).trans ((hphase t ht).trans (min_le_left _ _)))
    (fun t ht ↦ by
      have h1 : empRisk x y (gd x y lam η 0 t) ≤ 1 := by
        refine (hphase t ht).trans ((min_le_right _ _).trans ?_)
        rw [div_le_one hn0]; linarith [log_two_lt_d9]
      have h2 : lam / 2 * ‖gd x y lam η 0 t‖ ^ 2 ≤ 1 := by
        refine le_of_mul_le_mul_left ?_ hX0
        have e : X * (lam / 2 * ‖gd x y lam η 0 t‖ ^ 2) = (γ * ‖gd x y lam η 0 t‖) ^ 2 / 2 := by
          linear_combination (‖gd x y lam η 0 t‖ ^ 2 / 2) * hXγ
        have : (γ * ‖gd x y lam η 0 t‖) ^ 2 ≤ (4 * (η + ℓ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (hM t) 2
        rw [e]; linarith
      unfold regRisk; linarith)
    (by unfold tau₁; positivity)
  refine ⟨m, fun t ht ↦ ⟨(k t ht).1.trans ?_, (k t ht).2⟩⟩
  gcongr
  norm_num

theorem theorem1 : Theorem1.{u} :=
  ⟨20 ^ 4, by norm_num, 20 ^ 4, by norm_num, 20, by norm_num, theorem1With⟩

end LargeStepsizes

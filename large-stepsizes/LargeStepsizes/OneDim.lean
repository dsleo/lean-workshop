import LargeStepsizes.Lower

/-!
# Theorem 8: global convergence in dimension one

In coordinates along `wStar` the gradient is `λc - S(c)`. At the minimizer `S(c_λ) = λ c_λ`, which is
`O(λ ln(1/λ))`. This bounds the curvature near and beyond `c_λ` without the asymptotic expansion used
in the paper.
-/

open Real Filter Topology
open scoped InnerProductSpace

namespace LargeStepsizes

universe u

lemma sig_sub_le (z : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 1 / (1 + exp z) - 1 / (1 + exp (z + u)) ∧
      1 / (1 + exp z) - 1 / (1 + exp (z + u)) ≤ u * (1 / (1 + exp z)) := by
  constructor
  · rw [sub_nonneg]; gcongr; linarith
  · have h1 := sig_shift (z + u) u hu
    rw [add_sub_cancel_right] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos (-u)).le
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] at h2
    have h3 : 1 - u ≤ exp (-u) := by linarith [add_one_le_exp (-u)]
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1 / (1 + exp z) by positivity)
    linarith

/-- The scalar recursion: `e` crosses zero at most once, and overshoots by at most `η`. -/
lemma overshoot_once {e s : ℕ → ℝ} {a η K : ℝ} (_ha : 0 ≤ a) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hsmall : a + η * K ≤ 1 / 2) (hrec : ∀ t, e (t + 1) = (1 - a) * e t + η * s t)
    (hpos : ∀ t, 0 ≤ e t → s t ≤ 0 ∧ -(K * e t) ≤ s t)
    (hneg : ∀ t, e t ≤ 0 → 0 ≤ s t ∧ s t ≤ 1)
    (hnear : ∀ t, e t ≤ 0 → -1 ≤ e t → s t ≤ -(K * e t)) (t : ℕ) :
    |e t| ≤ (1 + 2 * η) * ((1 - a) ^ t * |e 0|) ∧ (e t ≤ 0 → |e t| ≤ (1 - a) ^ t * |e 0|) := by
  have hηK : 0 ≤ η * K := by positivity
  have ha2 : 1 / 2 ≤ 1 - a := by linarith
  induction t with
  | zero =>
    simp only [pow_zero, one_mul]
    exact ⟨by nlinarith [abs_nonneg (e 0)], fun _ ↦ le_rfl⟩
  | succ t ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    set M := (1 - a) ^ t * |e 0| with hM
    have hM0 : 0 ≤ M := by positivity
    have hM' : (1 - a) ^ (t + 1) * |e 0| = (1 - a) * M := by rw [hM]; ring
    rw [hM', hrec]
    have hwiden {v : ℝ} (h : |v| ≤ (1 - a) * M) : |v| ≤ (1 + 2 * η) * ((1 - a) * M) := by
      have : 0 ≤ 2 * η * ((1 - a) * M) := by positivity
      linarith
    rcases le_total 0 (e t) with h | h
    · obtain ⟨s₁, s₂⟩ := hpos t h
      have t₁ := mul_le_mul_of_nonneg_left s₁ hη
      have t₂ := mul_le_mul_of_nonneg_left s₂ hη
      have t₃ : 0 ≤ (1 - a - η * K) * e t := mul_nonneg (by linarith) h
      have t₄ : 0 ≤ (1 - a) * e t + η * s t := by linarith
      rw [abs_of_nonneg h] at ih₁
      have t₅ := mul_le_mul_of_nonneg_left ih₁ (show 0 ≤ 1 - a by linarith)
      refine ⟨by rw [abs_of_nonneg t₄]; linarith, fun h' ↦ ?_⟩
      rw [le_antisymm h' t₄, abs_zero]
      positivity
    · obtain ⟨s₁, s₂⟩ := hneg t h
      have ih₂ := ih₂ h
      rw [abs_of_nonpos h] at ih₂
      have t₁ := mul_nonneg hη s₁
      have t₂ := mul_le_mul_of_nonneg_left s₂ hη
      have t₃ := mul_le_mul_of_nonneg_left ih₂ (show 0 ≤ 1 - a by linarith)
      have hin (h' : (1 - a) * e t + η * s t ≤ 0) : |(1 - a) * e t + η * s t| ≤ (1 - a) * M := by
        rw [abs_of_nonpos h']; linarith
      refine ⟨?_, hin⟩
      rcases le_or_gt ((1 - a) * e t + η * s t) 0 with h' | h'
      · exact hwiden (hin h')
      · have hfar : e t < -1 := by
          by_contra! hc
          have := mul_le_mul_of_nonneg_left (hnear t h hc) hη
          have : (1 - a - η * K) * e t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
          linarith
        rw [abs_of_pos h']
        have t₄ : (1 - a) * e t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
        have t₅ : 1 / 2 * 1 ≤ (1 - a) * M := by gcongr; linarith
        have t₆ := mul_le_mul_of_nonneg_left t₅ (show 0 ≤ 2 * η by positivity)
        linarith

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
  {x : Fin n → H} {y : Fin n → ℝ} {γ lam η : ℝ} {wStar wMin : H}

/-- The gradient vanishes at the minimizer. -/
lemma BoundedSeparable.grad_min (h : BoundedSeparable x y γ wStar) (hn : 0 < n) (hl : 0 < lam)
    (hmin : IsMinOn (regRisk x y lam) Set.univ wMin) : gradEmp x y wMin + lam • wMin = 0 := by
  have h1 := h.grad_sq_le hl hmin wMin (β := 2 * lam + lam * ‖wMin‖ + 2 * exp 2 * 1)
    (by positivity) (by nlinarith [mul_nonneg hl.le (norm_nonneg wMin), exp_pos 2])
    (by nlinarith [exp_pos 2]) (by
      have := mul_le_mul_of_nonneg_left (gradPot_le_one (x := x) (y := y) hn wMin)
        (show 0 ≤ 2 * exp 2 by positivity)
      have := mul_nonneg hl.le (norm_nonneg wMin)
      linarith)
  rw [sub_self, mul_zero] at h1
  exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h1 (sq_nonneg _)))

/-- `‖w_λ‖ = O(ln(1/λ))`. -/
lemma BoundedSeparable.norm_min_le (h : BoundedSeparable x y γ wStar) (hn : 0 < n) (hl : 0 < lam)
    (hL : 1 ≤ log (1 / lam)) (hmin : IsMinOn (regRisk x y lam) Set.univ wMin) :
    ‖wMin‖ ≤ 2 * (log (1 / lam) / γ) := by
  have hγ := h.margin_pos
  have h1 := h.min_le hn hl hL hmin
  have h2 := empRisk_nonneg (x := x) (y := y) wMin
  refine le_of_sq_le_sq ?_ (by positivity)
  refine le_of_mul_le_mul_left ?_ (show 0 < lam / 2 by positivity)
  have e : lam / 2 * (2 * (log (1 / lam) / γ)) ^ 2 = 2 * (lam * log (1 / lam) ^ 2) / γ ^ 2 := by
    ring
  rw [e]
  unfold regRisk at h1
  linarith

/-- `S(c) = (1/n) ∑ᵢ zᵢ / (1 + exp(zᵢ c))` with `zᵢ = yᵢ xᵢᵀw*`. -/
noncomputable def lineGrad (x : Fin n → H) (y : Fin n → ℝ) (wStar : H) (c : ℝ) : ℝ :=
  (1 / n) * ∑ i, 1 / (1 + exp (y i * ⟪x i, c • wStar⟫_ℝ)) * (y i * ⟪x i, wStar⟫_ℝ)

lemma inner_gradEmp_smul (c : ℝ) :
    ⟪gradEmp x y (c • wStar), wStar⟫_ℝ = -lineGrad x y wStar c := by
  rw [inner_gradEmp, lineGrad, ← mul_neg, ← Finset.sum_neg_distrib]
  simp only [neg_mul]

lemma BoundedSeparable.margin_le (h : BoundedSeparable x y γ wStar) (i : Fin n) :
    y i * ⟪x i, wStar⟫_ℝ ≤ 1 := by
  simpa [h.norm_wStar] using (abs_le.1 (h.abs_margin_le i wStar)).2

lemma BoundedSeparable.lineGrad_nonneg (h : BoundedSeparable x y γ wStar) (c : ℝ) :
    0 ≤ lineGrad x y wStar c :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (by positivity) (h.margin_pos.le.trans (h.margin i)))

lemma BoundedSeparable.lineGrad_le_one (h : BoundedSeparable x y γ wStar) (hn : 0 < n) (c : ℝ) :
    lineGrad x y wStar c ≤ 1 := by
  rw [← avg_const hn 1]
  refine avg_le_avg fun i ↦ ?_
  have h1 : 1 / (1 + exp (y i * ⟪x i, c • wStar⟫_ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [exp_pos (y i * ⟪x i, c • wStar⟫_ℝ)]
  have h2 := h.margin_le i
  have h3 := h.margin_pos.le.trans (h.margin i)
  exact (mul_le_mul h1 h2 h3 zero_le_one).trans_eq (one_mul 1)

/-- `S` decreases, at relative rate at most one. -/
lemma BoundedSeparable.lineGrad_sub (h : BoundedSeparable x y γ wStar) (c : ℝ) {d : ℝ}
    (hd : 0 ≤ d) : 0 ≤ lineGrad x y wStar c - lineGrad x y wStar (c + d) ∧
      lineGrad x y wStar c - lineGrad x y wStar (c + d) ≤ d * lineGrad x y wStar c := by
  have hz (i : Fin n) : y i * ⟪x i, (c + d) • wStar⟫_ℝ =
      y i * ⟪x i, c • wStar⟫_ℝ + d * (y i * ⟪x i, wStar⟫_ℝ) := by
    simp only [real_inner_smul_right]; ring
  have h3 (i : Fin n) := h.margin_pos.le.trans (h.margin i)
  have hs (i : Fin n) := sig_sub_le (y i * ⟪x i, c • wStar⟫_ℝ) (mul_nonneg hd (h3 i))
  have e : lineGrad x y wStar c - lineGrad x y wStar (c + d) = (1 / n : ℝ) * ∑ i,
      (1 / (1 + exp (y i * ⟪x i, c • wStar⟫_ℝ)) - 1 / (1 + exp (y i * ⟪x i, c • wStar⟫_ℝ +
        d * (y i * ⟪x i, wStar⟫_ℝ)))) * (y i * ⟪x i, wStar⟫_ℝ) := by
    simp only [lineGrad, hz, sub_mul, Finset.sum_sub_distrib, mul_sub]
  rw [e]
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hs i).1 (h3 i))
  · rw [lineGrad, mul_left_comm d, Finset.mul_sum _ _ d]
    refine avg_le_avg fun i ↦ ?_
    refine (mul_le_mul_of_nonneg_right ((hs i).2.trans ?_) (h3 i)).trans_eq (mul_assoc d _ _)
    gcongr
    exact mul_le_of_le_one_right hd (h.margin_le i)

end

theorem theorem8 : Theorem8.{u} := by
  intro H _ _ _ n x y γ wStar hdim hn h
  have hγ := h.margin_pos
  have hγ1 := h.margin_le_one
  have hw0 : wStar ≠ 0 := by
    intro h0; simpa [h0] using h.norm_wStar
  have hws : ⟪wStar, wStar⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h.norm_wStar]; norm_num
  have hline (v : H) : v = ⟪v, wStar⟫_ℝ • wStar := by
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' wStar hw0).1 hdim v
    rw [real_inner_smul_left, hws, mul_one]
  have hnorm (v : H) : ‖v‖ = |⟪v, wStar⟫_ℝ| := by
    conv_lhs => rw [hline v]
    rw [norm_smul, h.norm_wStar, mul_one, Real.norm_eq_abs]
  set κ := γ / 12 with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨256 / κ ^ 2 + 3, by linarith [show 0 < 256 / κ ^ 2 by positivity], 14 / γ,
    show 1 < 14 / γ by rw [lt_div_iff₀ hγ]; linarith, 3, by norm_num, ?_⟩
  intro lam η w₀ wMin hl hlam hη hηle hmin
  have hC : 256 / κ ^ 2 + 3 ≤ 1 / lam := by
    rwa [le_one_div (by positivity) hl]
  have h256 : 0 < 256 / κ ^ 2 := by positivity
  have h3 : 3 ≤ 1 / lam := by linarith
  have hΛ : 1 ≤ log (1 / lam) := by
    rw [le_log_iff_exp_le (by positivity)]; linarith [exp_one_lt_d9]
  have hsq := lam_log_sq_le hl hκ0 h3 (by linarith)
  have hgrad0 := h.grad_min hn hl hmin
  have hnmin := h.norm_min_le hn hl hΛ hmin
  rw [etaCrit] at hηle
  set Λ := log (1 / lam)
  have hlΛ : lam * Λ ≤ κ := by
    refine le_trans ?_ hsq
    gcongr; exact le_self_pow₀ hΛ two_ne_zero
  have hηΛ : η * (lam * Λ) ≤ γ / 14 := by
    rw [div_div, le_div_iff₀ (by positivity)] at hηle
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_right hηle hγ.le
    have e : η * (lam * Λ * (14 / γ)) * γ = η * (lam * Λ) * 14 := by field_simp
    linarith
  -- coordinates along `wStar`
  set cMin := ⟪wMin, wStar⟫_ℝ with hcMin
  set c : ℕ → ℝ := fun t ↦ ⟪gd x y lam η w₀ t, wStar⟫_ℝ with hc
  have hSmin : lineGrad x y wStar cMin = lam * cMin := by
    have h1 := congrArg (⟪·, wStar⟫_ℝ) hgrad0
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at h1
    rw [hline wMin, inner_gradEmp_smul, ← hcMin] at h1
    rw [real_inner_smul_left, hws, mul_one] at h1
    linarith
  have hcM : cMin ≤ 2 * (Λ / γ) := by
    rw [hnorm] at hnmin; exact (le_abs_self _).trans hnmin
  have hrec (t : ℕ) : c (t + 1) - cMin = (1 - η * lam) * (c t - cMin) +
      η * (lineGrad x y wStar (c t) - lineGrad x y wStar cMin) := by
    have h1 : c (t + 1) = c t - η * (-lineGrad x y wStar (c t) + lam * c t) := by
      simp only [hc]
      rw [gd_step, inner_sub_left, real_inner_smul_left, inner_add_left, real_inner_smul_left]
      conv_lhs => rw [hline (gd x y lam η w₀ t), inner_gradEmp_smul]
      rw [real_inner_smul_left, hws, mul_one]
    rw [h1, hSmin]; ring
  set K := exp 1 * lineGrad x y wStar cMin with hK
  have hS0 := h.lineGrad_nonneg cMin
  have hK0 : 0 ≤ K := by positivity
  have he1 := exp_one_lt_d9
  have hsmall : η * lam + η * K ≤ 1 / 2 := by
    have h1 : lineGrad x y wStar cMin ≤ 2 * (lam * Λ) / γ := by
      rw [hSmin]
      calc lam * cMin ≤ lam * (2 * (Λ / γ)) := by gcongr
        _ = _ := by ring
    have h2 : K ≤ 2.72 * (2 * (lam * Λ) / γ) := by rw [hK]; gcongr; linarith
    have h3 : lam ≤ lam * Λ / γ := by
      rw [le_div_iff₀ hγ]; gcongr; linarith
    have h4 : η * (lam * Λ / γ) ≤ 1 / 14 := by
      calc η * (lam * Λ / γ) = η * (lam * Λ) / γ := by ring
        _ ≤ γ / 14 / γ := by gcongr
        _ = 1 / 14 := by field_simp
    have h5 := mul_le_mul_of_nonneg_left h2 hη.le
    have h6 := mul_le_mul_of_nonneg_left h3 hη.le
    have e : η * (2.72 * (2 * (lam * Λ) / γ)) = 5.44 * (η * (lam * Λ / γ)) := by ring
    linarith
  have hrate := overshoot_once (e := fun t ↦ c t - cMin)
    (s := fun t ↦ lineGrad x y wStar (c t) - lineGrad x y wStar cMin) (a := η * lam) (η := η)
    (K := K) (by positivity) hη.le hK0 hsmall hrec
    (fun t ht ↦ by
      obtain ⟨p₁, p₂⟩ := h.lineGrad_sub cMin ht
      rw [add_sub_cancel] at p₁ p₂
      refine ⟨by linarith, ?_⟩
      have : (c t - cMin) * lineGrad x y wStar cMin ≤ K * (c t - cMin) := by
        rw [hK, mul_comm]
        gcongr
        exact le_mul_of_one_le_left hS0 (by linarith [add_one_le_exp (1 : ℝ)])
      linarith)
    (fun t ht ↦ by
      obtain ⟨p₁, -⟩ := h.lineGrad_sub (c t) (show 0 ≤ cMin - c t by linarith)
      rw [add_sub_cancel] at p₁
      exact ⟨p₁, by linarith [h.lineGrad_le_one hn (c t)]⟩)
    (fun t ht ht1 ↦ by
      have hd : 0 ≤ cMin - c t := by linarith
      obtain ⟨-, p₂⟩ := h.lineGrad_sub (c t) hd
      rw [add_sub_cancel] at p₂
      have hSc : lineGrad x y wStar (c t) ≤ K := by
        rw [hK, lineGrad, lineGrad, mul_left_comm (exp 1), Finset.mul_sum _ _ (exp 1)]
        refine avg_le_avg fun i ↦ ?_
        rw [← mul_assoc (exp 1)]
        refine mul_le_mul_of_nonneg_right ?_ (h.margin_pos.le.trans (h.margin i))
        refine le_trans ?_ (sig_shift _ 1 one_pos.le)
        gcongr
        simp only [real_inner_smul_right]
        have := mul_le_mul_of_nonneg_left (h.margin_le i) hd
        linarith
      have := mul_le_mul_of_nonneg_left hSc hd
      linarith)
  have hdist (t : ℕ) : ‖gd x y lam η w₀ t - wMin‖ = |c t - cMin| := by
    rw [hnorm, inner_sub_left]
  have ha0 : 0 < η * lam := by positivity
  have ha1 : η * lam ≤ 1 / 2 := by linarith [mul_nonneg hη.le hK0]
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [hdist]
    have hp : Tendsto (fun t : ℕ ↦ (1 + 2 * η) * ((1 - η * lam) ^ t * |c 0 - cMin|)) atTop
        (𝓝 ((1 + 2 * η) * (0 * |c 0 - cMin|))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const _).const_mul _
    rw [zero_mul, mul_zero] at hp
    exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun t ↦ (hrate t).1) hp
  · intro ε hε hε1 t ht
    -- the gap is at most `2 ‖w - w_λ‖²`
    have hgap : regRisk x y lam (gd x y lam η w₀ t) - regRisk x y lam wMin ≤
        2 * |c t - cMin| ^ 2 := by
      have h1 := regRisk_strong (x := x) (y := y) lam (gd x y lam η w₀ t) wMin
      have h2 : ⟪gradEmp x y (gd x y lam η w₀ t) + lam • gd x y lam η w₀ t,
          wMin - gd x y lam η w₀ t⟫_ℝ =
          (lam * c t - lineGrad x y wStar (c t)) * (cMin - c t) := by
        have e : wMin - gd x y lam η w₀ t = (cMin - c t) • wStar := by
          rw [hline (wMin - gd x y lam η w₀ t), inner_sub_left]
        rw [e, real_inner_smul_right, inner_add_left, real_inner_smul_left]
        conv_lhs => rw [hline (gd x y lam η w₀ t), inner_gradEmp_smul]
        rw [real_inner_smul_left, hws, mul_one]
        simp only [hc]
        ring
      have h3 : 0 ≤ lam / 2 * ‖wMin - gd x y lam η w₀ t‖ ^ 2 := by positivity
      have h4 : |lineGrad x y wStar (c t) - lineGrad x y wStar cMin| ≤ |c t - cMin| := by
        rcases le_total (c t) cMin with hle | hle
        · obtain ⟨p₁, p₂⟩ := h.lineGrad_sub (c t) (sub_nonneg.2 hle)
          rw [add_sub_cancel] at p₁ p₂
          rw [abs_of_nonneg p₁, abs_of_nonpos (by linarith)]
          have := mul_le_mul_of_nonneg_left (h.lineGrad_le_one hn (c t)) (sub_nonneg.2 hle)
          linarith
        · obtain ⟨p₁, p₂⟩ := h.lineGrad_sub cMin (sub_nonneg.2 hle)
          rw [add_sub_cancel] at p₁ p₂
          rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
          have := mul_le_mul_of_nonneg_left (h.lineGrad_le_one hn cMin) (sub_nonneg.2 hle)
          linarith
      have hlam1 : lam ≤ 1 := by
        have : 1 ≤ 1 / lam := by linarith
        rwa [one_le_div hl] at this
      have h5 : (lam * c t - lineGrad x y wStar (c t)) * (c t - cMin) =
          lam * |c t - cMin| ^ 2 -
            (lineGrad x y wStar (c t) - lineGrad x y wStar cMin) * (c t - cMin) := by
        rw [sq_abs, hSmin]; ring
      have h6 : -((lineGrad x y wStar (c t) - lineGrad x y wStar cMin) * (c t - cMin)) ≤
          |c t - cMin| ^ 2 := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul, sq]; gcongr
      have h7 : lam * |c t - cMin| ^ 2 ≤ 1 * |c t - cMin| ^ 2 := by gcongr
      rw [h2] at h1
      linarith
    refine hgap.trans ?_
    set b := 1 / (lam * Λ) with hb
    have hlΛ0 : 0 < lam * Λ := by positivity
    have hκ1 : κ ≤ 1 / 12 := by rw [hκ]; gcongr
    have hb12 : 12 / γ ≤ b := by
      rw [hb, div_le_div_iff₀ hγ hlΛ0]; rw [hκ] at hlΛ; linarith
    have hbΛ : Λ ≤ b := by
      rw [hb, le_div_iff₀ hlΛ0]
      have e : Λ * (lam * Λ) = lam * Λ ^ 2 := by ring
      linarith
    have hb1 : 1 ≤ b := hΛ.trans hbΛ
    set Q := (‖w₀‖ + 1) / (ε * lam * Λ) with hQ
    have hQb : Q = (‖w₀‖ + 1) * b / ε := by rw [hQ, hb]; field_simp
    have hbQ : b ≤ Q := by
      rw [hQb, le_div_iff₀ hε]
      have : b * ε ≤ b * 1 := by gcongr
      nlinarith [norm_nonneg w₀, mul_nonneg (norm_nonneg w₀) (zero_le_one.trans hb1)]
    have hQ0 : 0 < Q := by linarith
    have hexp : (1 - η * lam) ^ t ≤ 1 / Q ^ 3 := by
      calc (1 - η * lam) ^ t ≤ exp (-(η * lam)) ^ t := by
            gcongr
            · linarith
            · linarith [add_one_le_exp (-(η * lam))]
        _ = exp (-(η * lam * t)) := by rw [← exp_natCast_mul]; ring_nf
        _ ≤ exp (-(3 * log Q)) := by
            refine exp_le_exp.2 (neg_le_neg ?_)
            have := mul_le_mul_of_nonneg_left ht ha0.le
            have e : η * lam * (3 * (1 / (η * lam) * log Q)) = 3 * log Q := by field_simp
            linarith
        _ = 1 / Q ^ 3 := by
            rw [exp_neg, one_div, show 3 * log Q = log (Q ^ 3) by rw [log_pow]; norm_num,
              exp_log (by positivity)]
    have hηb : η ≤ b := by
      refine hηle.trans (div_le_self (by positivity) ?_)
      rw [le_div_iff₀ hγ]; linarith
    have he0 : |c 0 - cMin| ≤ 2 / γ * ((‖w₀‖ + 1) * Λ) := by
      rw [← hdist, gd_zero]
      refine (norm_sub_le _ _).trans ?_
      have h2γ : 2 ≤ 2 / γ := by rw [le_div_iff₀ hγ]; linarith
      have h1 : ‖w₀‖ * 1 ≤ 2 / γ * ‖w₀‖ * Λ := by
        have : 1 * ‖w₀‖ ≤ 2 / γ * ‖w₀‖ := by gcongr; linarith
        gcongr; linarith
      have e : 2 / γ * ((‖w₀‖ + 1) * Λ) = 2 / γ * ‖w₀‖ * Λ + 2 * (Λ / γ) := by ring
      linarith
    have hfin : |c t - cMin| ≤ ε / 2 := by
      calc |c t - cMin| ≤ (1 + 2 * η) * ((1 - η * lam) ^ t * |c 0 - cMin|) := (hrate t).1
        _ ≤ (3 * b) * (1 / Q ^ 3 * (2 / γ * ((‖w₀‖ + 1) * Λ))) := by
            have hp : 0 ≤ (1 - η * lam) ^ t := pow_nonneg (by linarith) t
            exact mul_le_mul (by linarith)
              (mul_le_mul hexp he0 (abs_nonneg _) (by positivity))
              (mul_nonneg hp (abs_nonneg _)) (by positivity)
        _ = ((‖w₀‖ + 1) * b) * (12 / γ) * Λ / Q ^ 3 / 2 := by ring
        _ ≤ (Q * ε) * Q * Q / Q ^ 3 / 2 := by
            have e : (‖w₀‖ + 1) * b = Q * ε := by rw [hQb]; field_simp
            rw [e]
            gcongr
            · exact hb12.trans hbQ
            · exact hbΛ.trans hbQ
        _ = ε / 2 := by field_simp
    calc 2 * |c t - cMin| ^ 2 ≤ 2 * (ε / 2) ^ 2 := by gcongr
      _ ≤ ε := by nlinarith

end LargeStepsizes

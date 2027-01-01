import ShallowRelu.BalancedFlow

/-! # Balanced labels: constants, the hand-over and the random initialization -/

open MeasureTheory Filter Topology Set
open scoped Classical InnerProductSpace ENNReal

namespace ShallowRelu

/-- The clock `log (k u) + 1` is large but its square is at most `u`. -/
theorem exists_clock {k : ℝ} (hk : 0 < k) (G : ℝ) :
    ∃ U, ∀ u, U ≤ u → G ≤ Real.log (k * u) + 1 ∧ (Real.log (k * u) + 1) ^ 2 ≤ u := by
  have hk' : 0 < Real.exp 1 * k := by positivity
  have h1 : Tendsto (fun u : ℝ ↦ Real.exp 1 * k * u) atTop atTop := tendsto_id.const_mul_atTop hk'
  have h2 := (Real.isLittleO_pow_log_id_atTop (n := 2)).def (inv_pos.2 hk')
  have h3 := (h1.eventually h2).and (((Real.tendsto_log_atTop.comp h1).eventually_ge_atTop G).and
    (eventually_gt_atTop 0))
  obtain ⟨U, hU⟩ := eventually_atTop.1 h3
  refine ⟨U, fun u hu ↦ ?_⟩
  obtain ⟨a, b, c⟩ := hU u hu
  have e : Real.log (Real.exp 1 * k * u) = Real.log (k * u) + 1 := by
    rw [mul_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, add_comm]
  simp only [Function.comp_apply, e, id] at a b
  refine ⟨b, ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity),
    inv_mul_cancel_left₀ hk'.ne'] at a
  exact a

theorem extinctionDim_third {n p : ℕ} {ε : ℝ} (hn : 0 < n) (hp : 0 < p) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    extinctionDim n p (ε / 3) ≤ 81 * extinctionDim n p ε := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hz : ∀ z : ℝ, 2 ≤ z → 0 < Real.log z ∧ Real.log (3 * z) ≤ 3 * Real.log z := by
    intro z hz
    refine ⟨Real.log_pos (by linarith), ?_⟩
    rw [show 3 * Real.log z = Real.log (z ^ 3) by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by linarith)
    nlinarith [mul_le_mul hz hz (by norm_num) (by linarith)]
  obtain ⟨a1, a2⟩ := hz (2 * p / ε) (by rw [le_div_iff₀ hε]; nlinarith)
  obtain ⟨b1, b2⟩ := hz (2 * n * p / ε) (by
    rw [le_div_iff₀ hε]; nlinarith [mul_le_mul hn' hp' (by norm_num) (by linarith)])
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have l3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  have c1 : (Real.log (1 / (ε / 3)) / p) ^ 2 ≤ 8 + 2 * (Real.log (1 / ε) / p) ^ 2 := by
    have e : Real.log (1 / (ε / 3)) = Real.log 3 + Real.log (1 / ε) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
    have h1 : Real.log (1 / (ε / 3)) / p ≤ 2 + Real.log (1 / ε) / p := by
      rw [e, add_div]
      gcongr
      exact (div_le_self (Real.log_nonneg (by norm_num)) hp').trans l3
    have h2 : 0 ≤ Real.log (1 / (ε / 3)) / p := by
      rw [e]; exact div_nonneg (add_nonneg (Real.log_nonneg (by norm_num)) hl) (by linarith)
    nlinarith [sq_nonneg (Real.log (1 / ε) / p - 2)]
  unfold extinctionDim
  rw [show 2 * (p : ℝ) / (ε / 3) = 3 * (2 * p / ε) by field_simp,
    show 2 * (n : ℝ) * p / (ε / 3) = 3 * (2 * n * p / ε) by field_simp]
  have a0 : 0 ≤ Real.log (3 * (2 * p / ε)) := a1.le.trans (Real.log_le_log (by positivity) (by
    have : 0 < 2 * p / ε := by positivity
    linarith))
  have b0 : 0 ≤ Real.log (3 * (2 * n * p / ε)) := b1.le.trans (Real.log_le_log (by positivity) (by
    have : 0 < 2 * n * p / ε := by positivity
    linarith))
  calc _ ≤ (9 * (n + (Real.log (1 / ε) / p) ^ 2)) * (3 * Real.log (2 * p / ε)) *
        (3 * Real.log (2 * n * p / ε)) := by
        gcongr
        nlinarith [sq_nonneg (Real.log (1 / ε) / p), sq_nonneg (Real.log (1 / (ε / 3)) / p)]
    _ = _ := by ring

/-- The state at the end of the extinction phase is close to the initial one. -/
theorem handover {n p d : ℕ} {x : Fin n → Vec d} {y : Fin n → ℝ} {θ : ℝ → Params p d}
    {s : ℝ → Fin p → Fin n → ℝ} (h : IsGradientFlow x y θ s) (ho : OrthogonalInputs x) (hx : ∀ i, ‖x i‖ = 1)
    (hn : 0 < n) (hp : 0 < p) {cy Cy Δ η η₀ M : ℝ} (hcy : 0 < cy) (hy : ∀ i, |y i| ≤ Cy) (hCy : cy ≤ Cy)
    (hΔ : 0 < Δ) (hη₀ : 0 ≤ η₀) (hη₀1 : η₀ ≤ 1)
    (h1 : ∀ j, Δ ≤ (θ 0 j).1 ^ 2 - ‖(θ 0 j).2‖ ^ 2) (hM : ∀ j i, relu ⟪(θ 0 j).2, x i⟫_ℝ ≤ M) (hM0 : 0 ≤ M)
    (h2 : √n * M ≤ η₀) (e1 : η₀ ≤ cy * √Δ / (6 * Cy)) (e2 : η₀ * ((1 + 6 * Cy / cy) / √Δ) ≤ 5 * η * cy / Cy)
    (e3 : η₀ * (3 * Cy * ((1 + 6 * Cy / cy) / √Δ) / (cy * √Δ)) ≤ η / 3)
    (hnet : ∀ t ∈ Icc 0 (2 * n / (cy * √Δ) * M), ∀ i, |network (θ t) (x i)| < cy / 2) :
    (∀ j i, √n * relu ⟪(θ (2 * n / (cy * √Δ) * M) j).2, x i⟫_ℝ ≤ 5 * η * cy / Cy * |(θ 0 j).1|) ∧
    ∀ j, |(θ (2 * n / (cy * √Δ) * M) j).1 - (θ 0 j).1| ≤ η / 3 * |(θ 0 j).1| := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hnn : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn'.le
  have hD : 0 < √Δ := Real.sqrt_pos.2 hΔ
  have hC : 0 < Cy := hcy.trans_le hCy
  set T := 2 * n / (cy * √Δ) * M with hTd
  have hT : 0 ≤ T := by positivity
  have hb : ∀ j, ‖(θ 0 j).2‖ ≤ |(θ 0 j).1| := fun j ↦ by
    apply abs_le_of_sq_le_sq' _ (abs_nonneg _) |>.2
    rw [sq_abs]; linarith [h1 j]
  have ha : ∀ j, √Δ ≤ |(θ 0 j).1| := fun j ↦ by
    apply Real.sqrt_le_iff.2 ⟨abs_nonneg _, ?_⟩
    rw [sq_abs]; nlinarith [h1 j, sq_nonneg ‖(θ 0 j).2‖]
  have hTn : T / √n = 2 / (cy * √Δ) * (√n * M) := by
    rw [hTd, div_eq_iff hsn.ne']
    linear_combination (-(2 / (cy * √Δ) * M)) * hnn
  have hw := h.weights_at ho hx hn hb (R := 3 / 2 * Cy) hT (by positivity) (fun t ht i ↦ by
    rw [residual]
    exact (abs_sub _ _).trans (by linarith [hy i, hnet t ht i])) hM (by
    calc 2 * (3 / 2 * Cy) / √n * T = 3 * Cy * (T / √n) := by ring
      _ = 6 * Cy / (cy * √Δ) * (√n * M) := by rw [hTn]; ring
      _ ≤ 6 * Cy / (cy * √Δ) * (cy * √Δ / (6 * Cy)) := by gcongr; exact h2.trans e1
      _ = 1 := by field_simp)
  set k := (1 + 6 * Cy / cy) / √Δ with hk
  have hk0 : 0 < k := by positivity
  have hbd : ∀ j, M + 2 * |(θ 0 j).1| / n * (3 / 2 * Cy) * T ≤ M * k * |(θ 0 j).1| := by
    intro j
    have h3 : M ≤ M * (|(θ 0 j).1| / √Δ) := le_mul_of_one_le_right hM0 ((one_le_div hD).2 (ha j))
    calc _ ≤ M * (|(θ 0 j).1| / √Δ) + 2 * |(θ 0 j).1| / n * (3 / 2 * Cy) * T := by gcongr
      _ = _ := by rw [hTd, hk]; field_simp; ring
  refine ⟨fun j i ↦ ?_, fun j ↦ ?_⟩
  · calc _ ≤ √n * (M * k * |(θ 0 j).1|) := by gcongr; exact ((hw j).1 i).trans (hbd j)
      _ = (√n * M) * k * |(θ 0 j).1| := by ring
      _ ≤ η₀ * k * |(θ 0 j).1| := by gcongr
      _ ≤ _ := by gcongr
  · calc _ ≤ 3 / 2 * Cy * (M * k * |(θ 0 j).1|) * T := (hw j).2.trans (by gcongr; exact hbd j)
      _ = 3 / 2 * Cy * (M * k * |(θ 0 j).1|) * √n * (T / √n) := by field_simp
      _ = (√n * M) * (√n * M) * (3 * Cy * k / (cy * √Δ)) * |(θ 0 j).1| := by rw [hTn]; ring
      _ ≤ 1 * η₀ * (3 * Cy * k / (cy * √Δ)) * |(θ 0 j).1| := by gcongr; exact h2.trans hη₀1
      _ ≤ _ := by rw [one_mul]; gcongr

/-- What is needed of the initialization, for the class of sign `σ`. -/
def GoodClass {n p d : ℕ} (x : Fin n → Vec d) (y : Fin n → ℝ) (σ δ η τ m : ℝ) (θ : Params p d) : Prop :=
  (∀ i, |(1 / p) * ∑ j, (if 0 < σ * (θ j).1 ∧ 0 < ⟪(θ j).2, x i⟫_ℝ then (θ j).1 ^ 2 else 0) - m| ≤ η * m) ∧
  (1 / p) * ∑ j, (if Unbalanced x y σ δ (θ j) then (θ j).1 ^ 2 else 0) ≤ τ

theorem goodClass_prob {n p d : ℕ} {ν : Measure (ℝ × Vec d)} {K : ℝ} (h : IsInitLaw ν K) (hp : 0 < p)
    {x : Fin n → Vec d} (hx : Orthonormal ℝ x) {y : Fin n → ℝ} {Cy : ℝ} (hCy : 0 < Cy) (hy : ∀ i, |y i| ≤ Cy)
    {σ δ η τ A ζ : ℝ} (hσ : σ ≠ 0) (hδ : 0 < δ) (hτ : 0 < τ) (hη : 0 < η)
    (hm : 0 < (∫ q, q.1 ^ 2 ∂ν) / 4) (hA0 : 0 ≤ A)
    (hA : A * max ((2 * (8 * K ^ 2) / (η * ((∫ q, q.1 ^ 2 ∂ν) / 4))) ^ 2)
      (2 * (8 * K ^ 2) / (η * ((∫ q, q.1 ^ 2 ∂ν) / 4))) ≤ p) (hζ : 0 ≤ ζ) (h1 : n * (2 * Real.exp (-A)) ≤ ζ)
    (h2 : 2 * Real.exp (-(2 * δ ^ 2 * (∑ i, wt y σ i) / Cy ^ 2)) * K ^ 2 / τ ≤ ζ) :
    initMeasure p ν {θ | ¬ GoodClass x y σ δ η τ ((∫ q, q.1 ^ 2 ∂ν) / 4) θ} ≤ ENNReal.ofReal (2 * ζ) := by
  have := h.prob
  have hms := measurable_sg
  have k1 := h.mass_conc (p := p) (fun i ↦ hx.ne_zero i) hσ (mul_pos hη hm) hA hA0 hp
  have hv : ∑ i, wt y σ i ^ 2 ≤ Cy ^ 2 * ∑ i, wt y σ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [pow_two]
    refine mul_le_mul_of_nonneg_right ?_ (wt_nonneg σ i)
    unfold wt; split_ifs
    · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
    · positivity
  have hmeas : MeasurableSet {q : ℝ × Vec d | Unbalanced x y σ δ q} :=
    measurableSet_lt measurable_const (by fun_prop)
  have k2 := markov_mean (ν := ν) hp (f := fun q ↦ if Unbalanced x y σ δ q then q.1 ^ 2 else 0)
    (Measurable.ite hmeas (by fun_prop) measurable_const) (fun q ↦ by split_ifs <;> positivity) hτ
    (h.bad_mass hx (by positivity : 0 < Cy ^ 2) hδ hv)
  refine (measure_mono (t := {θ : Params p d | ¬ ∀ i, |(1 / p) * ∑ j, (if 0 < σ * (θ j).1 ∧
      0 < ⟪(θ j).2, x i⟫_ℝ then (θ j).1 ^ 2 else 0) - (∫ q, q.1 ^ 2 ∂ν) / 4| ≤ η * ((∫ q, q.1 ^ 2 ∂ν) / 4)} ∪
    {θ | ¬ (1 / p) * ∑ j, (if Unbalanced x y σ δ (θ j) then (θ j).1 ^ 2 else 0) ≤ τ}) fun θ hθ ↦ ?_).trans
    ((measure_union_le _ _).trans ?_)
  · by_contra hno
    simp only [mem_union, not_or, mem_ofPred_eq, not_not] at hno
    exact hθ hno
  · rw [two_mul, ENNReal.ofReal_add hζ hζ]
    exact add_le_add (k1.trans (ENNReal.ofReal_le_ofReal h1)) (k2.trans (ENNReal.ofReal_le_ofReal h2))

end ShallowRelu

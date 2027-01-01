import ShallowRelu.Typical

/-! # Random masses: each neuron is active on about half of a class -/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped InnerProductSpace ENNReal Classical

namespace ShallowRelu

/-- The sign of a number, with value `-1` at `0`. -/
noncomputable def sg (z : ℝ) : ℝ := if 0 < z then 1 else -1

theorem sg_sq (z : ℝ) : sg z ^ 2 = 1 := by unfold sg; split_ifs <;> norm_num

theorem measurable_sg : Measurable sg :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const

theorem sg_neg {z : ℝ} (hz : z ≠ 0) : sg (-z) = -sg z := by
  unfold sg
  rcases lt_or_gt_of_ne hz with h | h
  · simp [h, h.not_gt]
  · simp [h, h.not_gt]

/-- Average of an exponential over the sign vectors. -/
theorem sum_signs {n : ℕ} (c : Fin n → ℝ) :
    ∑ e : Fin n → Bool, Real.exp (∑ i, (if e i then 1 else -1) * c i) ≤
      2 ^ n * Real.exp ((∑ i, c i ^ 2) / 2) := by
  simp_rw [Real.exp_sum]
  have e3 := (Finset.prod_univ_sum (fun _ : Fin n ↦ (Finset.univ : Finset Bool))
    (fun i b ↦ Real.exp ((if b then 1 else -1) * c i))).symm
  rw [Fintype.piFinset_univ] at e3
  rw [e3]
  calc _ ≤ ∏ i, 2 * Real.exp (c i ^ 2 / 2) := by
        refine Finset.prod_le_prod₀
          (fun i _ ↦ Finset.sum_nonneg fun b _ ↦ (Real.exp_pos _).le) fun i _ ↦ ?_
        have := Real.cosh_le_exp_half_sq (c i)
        rw [Real.cosh_eq] at this
        simp
        linarith
    _ = _ := by rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_div]; simp

theorem measurable_pattern {d : ℕ} (r : ℝ) (v : Vec d) :
    Measurable fun q : ℝ × Vec d ↦ if 0 < r * q.1 ∧ 0 < ⟪q.2, v⟫_ℝ then q.1 ^ 2 else 0 := by
  have h1 : MeasurableSet {q : ℝ × Vec d | 0 < r * q.1} := measurableSet_lt measurable_const (by fun_prop)
  have h2 : MeasurableSet {q : ℝ × Vec d | 0 < ⟪q.2, v⟫_ℝ} := measurableSet_lt measurable_const (by fun_prop)
  exact Measurable.ite (h1.inter h2) (by fun_prop) measurable_const

variable {n p d : ℕ} {ν : Measure (ℝ × Vec d)} {K : ℝ}

/-- Markov's inequality for the mean over the neurons. -/
theorem markov_mean [IsProbabilityMeasure ν] (hp : 0 < p) {f : ℝ × Vec d → ℝ} (hf : Measurable f)
    (hf0 : ∀ q, 0 ≤ f q) {τ D : ℝ} (hτ : 0 < τ) (hD : ∫⁻ q, ENNReal.ofReal (f q) ∂ν ≤ ENNReal.ofReal D) :
    initMeasure p ν {θ | ¬ (1 / p) * ∑ j, f (θ j) ≤ τ} ≤ ENNReal.ofReal (D / τ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : {θ : Params p d | ¬ (1 / p) * ∑ j, f (θ j) ≤ τ} ⊆
      {θ | ENNReal.ofReal (p * τ) ≤ ∑ j, ENNReal.ofReal (f (θ j))} := by
    intro θ hθ
    simp only [mem_ofPred_eq, not_le] at hθ ⊢
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hf0 _]
    apply ENNReal.ofReal_le_ofReal
    rw [one_div, lt_inv_mul_iff₀ hp'] at hθ
    exact hθ.le
  have h2 : ∫⁻ θ, ∑ j, ENNReal.ofReal (f (θ j)) ∂(initMeasure p ν) ≤ ENNReal.ofReal (p * D) := by
    rw [lintegral_finsetSum _ fun j _ ↦ by fun_prop]
    calc _ = ∑ _j : Fin p, ∫⁻ q, ENNReal.ofReal (f q) ∂ν := Finset.sum_congr rfl fun j _ ↦
          (measurePreserving_eval (fun _ : Fin p ↦ ν) j).lintegral_comp (by fun_prop)
      _ ≤ ∑ _j : Fin p, ENNReal.ofReal D := Finset.sum_le_sum fun _ _ ↦ hD
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
  refine (measure_mono h1).trans ((meas_ge_le_lintegral_div
    (Finset.measurable_fun_sum _ fun j _ ↦ (hf.comp (measurable_pi_apply j)).ennreal_ofReal).aemeasurable
    (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_div_right h2 _).trans ?_))
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  apply le_of_eq; congr 1; field_simp

namespace IsInitLaw
variable (h : IsInitLaw ν K)
include h

theorem sq_int : Integrable (fun q ↦ q.1 ^ 2) ν ∧ ∫ q, q.1 ^ 2 ∂ν ≤ K ^ 2 := by
  have := h.prob
  have hK := h.K_pos
  obtain ⟨h1, h2⟩ := h.exp_int
  have hb : ∀ q : ℝ × Vec d, q.1 ^ 2 ≤ K ^ 2 * (Real.exp ((q.1 ^ 2 + ‖q.2‖ ^ 2) / K ^ 2) - 1) := by
    intro q
    have h3 := Real.add_one_le_exp ((q.1 ^ 2 + ‖q.2‖ ^ 2) / K ^ 2)
    calc q.1 ^ 2 ≤ K ^ 2 * ((q.1 ^ 2 + ‖q.2‖ ^ 2) / K ^ 2) := by
          rw [mul_div_cancel₀ _ (by positivity)]; linarith [sq_nonneg ‖q.2‖]
      _ ≤ _ := by gcongr; linarith
  have h3 : Integrable (fun q ↦ K ^ 2 * (Real.exp ((q.1 ^ 2 + ‖q.2‖ ^ 2) / K ^ 2) - 1)) ν :=
    (h1.sub (integrable_const 1)).const_mul _
  have h4 : Integrable (fun q : ℝ × Vec d ↦ q.1 ^ 2) ν := h3.mono' (by fun_prop)
    (Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hb q)
  refine ⟨h4, (integral_mono h4 h3 hb).trans ?_⟩
  rw [integral_const_mul, integral_sub h1 (integrable_const 1)]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  nlinarith [sq_nonneg K]

/-- The mass on a random pattern of signs concentrates: average over the reflections. -/
theorem sign_mgf {x : Fin n → Vec d} (hx : Orthonormal ℝ x) (c : Fin n → ℝ) :
    ∫⁻ q, ENNReal.ofReal (q.1 ^ 2 * Real.exp (∑ i, c i * sg ⟪q.2, x i⟫_ℝ)) ∂ν ≤
      ENNReal.ofReal (Real.exp ((∑ i, c i ^ 2) / 2) * ∫ q, q.1 ^ 2 ∂ν) := by
  have := h.prob
  have hms := measurable_sg
  set F : ℝ × Vec d → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (q.1 ^ 2 * Real.exp (∑ i, c i * sg ⟪q.2, x i⟫_ℝ))
  have hF : Measurable F := by fun_prop
  set V : (Fin n → Bool) → Submodule ℝ (Vec d) := fun e ↦ Submodule.span ℝ (x '' {i | e i = false})
  set R : (Fin n → Bool) → (Vec d ≃ₗᵢ[ℝ] Vec d) := fun e ↦ (V e)ᗮ.reflection
  have hR : ∀ e i, R e (x i) = (if e i then (1 : ℝ) else -1) • x i := by
    intro e i
    cases hi : e i
    · have h1 : x i ∈ V e := Submodule.subset_span ⟨i, hi, rfl⟩
      have h2 : x i ∈ (V e)ᗮᗮ := Submodule.le_orthogonal_orthogonal _ h1
      simpa [R] using Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg h2
    · have h1 : x i ∈ (V e)ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        induction hu using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨k, hk, rfl⟩ := hu
          have hki : k ≠ i := by rintro rfl; simp [hi] at hk
          exact hx.2 hki
        | zero => simp
        | add u v _ _ h3 h4 => rw [inner_add_left, h3, h4, add_zero]
        | smul a u _ h3 => rw [inner_smul_left, h3, mul_zero]
      simpa [R] using Submodule.reflection_mem_subspace_eq_self h1
  have h1 : ∀ e, ∫⁻ q, F (q.1, R e q.2) ∂ν = ∫⁻ q, F q ∂ν := fun e ↦ by
    conv_rhs => rw [← h.rotation (R e)]
    rw [lintegral_map hF (by fun_prop)]
  have h0 : ∀ᵐ q ∂ν, ∀ i, ⟪q.2, x i⟫_ℝ ≠ 0 := ae_all_iff.2 fun i ↦ by
    rw [ae_iff]; simpa using h.hyperplane_null (hx.ne_zero i)
  have h2 : ∀ᵐ q ∂ν, ∑ e, F (q.1, R e q.2) ≤
      ENNReal.ofReal (2 ^ n * Real.exp ((∑ i, c i ^ 2) / 2)) * ENNReal.ofReal (q.1 ^ 2) := by
    filter_upwards [h0] with q hq
    simp only [F]
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ by positivity, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Finset.mul_sum, mul_comm (q.1 ^ 2)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have e1 : ∀ e : Fin n → Bool, ∑ i, c i * sg ⟪R e q.2, x i⟫_ℝ =
        ∑ i, (if e i then 1 else -1) * (c i * sg ⟪q.2, x i⟫_ℝ) := by
      intro e
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have e2 : ⟪R e q.2, x i⟫_ℝ = (if e i then (1 : ℝ) else -1) * ⟪q.2, x i⟫_ℝ := by
        have e3 : ⟪R e q.2, R e (x i)⟫_ℝ = ⟪q.2, x i⟫_ℝ := (R e).inner_map_map _ _
        rw [hR, inner_smul_right] at e3
        rw [← e3]
        cases e i <;> simp
      rw [e2]
      cases e i
      · simp only [Bool.false_eq_true, ite_false, neg_mul, one_mul, sg_neg (hq i)]; ring
      · simp
    simp_rw [e1]
    refine (sum_signs _).trans (le_of_eq ?_)
    simp only [mul_pow, sg_sq, mul_one]
  have h3 : (2 : ℝ≥0∞) ^ n * ∫⁻ q, F q ∂ν ≤
      2 ^ n * ENNReal.ofReal (Real.exp ((∑ i, c i ^ 2) / 2) * ∫ q, q.1 ^ 2 ∂ν) := by
    calc _ = ∑ e : Fin n → Bool, ∫⁻ q, F (q.1, R e q.2) ∂ν := by simp [h1]
      _ = ∫⁻ q, ∑ e : Fin n → Bool, F (q.1, R e q.2) ∂ν := by
          rw [lintegral_finsetSum _ fun e _ ↦ by fun_prop]
      _ ≤ ∫⁻ q, ENNReal.ofReal (2 ^ n * Real.exp ((∑ i, c i ^ 2) / 2)) * ENNReal.ofReal (q.1 ^ 2) ∂ν :=
          lintegral_mono_ae h2
      _ = _ := by
          rw [lintegral_const_mul _ (by fun_prop),
            ← ofReal_integral_eq_lintegral_ofReal h.sq_int.1 (Eventually.of_forall fun q ↦ sq_nonneg _),
            ← ENNReal.ofReal_mul (by positivity), mul_assoc, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (by norm_num)]
          norm_num
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 h3

/-- Neurons whose active examples do not carry about half of the weights `v` have little mass. -/
theorem bad_mass {x : Fin n → Vec d} (hx : Orthonormal ℝ x) {v : Fin n → ℝ} {δ Q Z : ℝ} (hZ : 0 < Z)
    (hδ : 0 < δ) (hv : ∑ i, v i ^ 2 ≤ Z * Q) :
    ∫⁻ q, ENNReal.ofReal (if 2 * δ * Q < |∑ i, v i * sg ⟪q.2, x i⟫_ℝ| then q.1 ^ 2 else 0) ∂ν ≤
      ENNReal.ofReal (2 * Real.exp (-(2 * δ ^ 2 * Q / Z)) * K ^ 2) := by
  have hms := measurable_sg
  set l := 2 * δ / Z
  have hl : 0 < l := by positivity
  set G : ℝ → ℝ × Vec d → ℝ := fun r q ↦ q.1 ^ 2 * Real.exp (∑ i, (r * v i) * sg ⟪q.2, x i⟫_ℝ)
  have hG : ∀ r, Measurable (G r) := fun r ↦ by fun_prop
  have h1 : ∀ r, r ^ 2 = l ^ 2 → ∫⁻ q, ENNReal.ofReal (Real.exp (-(l * (2 * δ * Q))) * G r q) ∂ν ≤
      ENNReal.ofReal (Real.exp (-(2 * δ ^ 2 * Q / Z)) * K ^ 2) := by
    intro r hr
    simp_rw [ENNReal.ofReal_mul (Real.exp_pos (-(l * (2 * δ * Q)))).le]
    rw [lintegral_const_mul _ (hG r).ennreal_ofReal]
    refine (mul_le_mul_right (h.sign_mgf hx fun i ↦ r * v i) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul (Real.exp_le_exp.2 ?_) h.sq_int.2 (integral_nonneg fun q ↦ sq_nonneg _) (Real.exp_pos _).le
    simp_rw [mul_pow, hr]
    rw [← Finset.mul_sum]
    have h2 : l ^ 2 * ∑ i, v i ^ 2 ≤ l ^ 2 * (Z * Q) := by gcongr
    have h3 : l ^ 2 * (Z * Q) = 4 * δ ^ 2 * Q / Z := by simp only [l]; field_simp; ring
    have h4 : l * (2 * δ * Q) = 4 * δ ^ 2 * Q / Z := by simp only [l]; field_simp; ring
    have h5 : 2 * δ ^ 2 * Q / Z = 4 * δ ^ 2 * Q / Z / 2 := by ring
    rw [h4, h5]; linarith
  calc _ ≤ ∫⁻ q, (ENNReal.ofReal (Real.exp (-(l * (2 * δ * Q))) * G l q) +
        ENNReal.ofReal (Real.exp (-(l * (2 * δ * Q))) * G (-l) q)) ∂ν := by
        refine lintegral_mono fun q ↦ ?_
        have g0 : ∀ r, 0 ≤ Real.exp (-(l * (2 * δ * Q))) * G r q := fun r ↦ by positivity
        rw [← ENNReal.ofReal_add (g0 _) (g0 _)]
        apply ENNReal.ofReal_le_ofReal
        split_ifs with hq
        · have g1 : ∀ r, 2 * δ * Q * l ≤ r * ∑ i, v i * sg ⟪q.2, x i⟫_ℝ →
              q.1 ^ 2 ≤ Real.exp (-(l * (2 * δ * Q))) * G r q := by
            intro r hr
            have e1 : Real.exp (-(l * (2 * δ * Q))) * G r q =
                q.1 ^ 2 * Real.exp (r * ∑ i, v i * sg ⟪q.2, x i⟫_ℝ - 2 * δ * Q * l) := by
              simp only [G]
              rw [mul_left_comm, ← Real.exp_add, Finset.mul_sum]
              congr 2
              simp only [mul_assoc]; ring
            rw [e1]
            exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (by linarith))
          rcases lt_abs.1 hq with h2 | h2
          · have := g1 l (by nlinarith)
            linarith [g0 (-l)]
          · have := g1 (-l) (by nlinarith)
            linarith [g0 l]
        · linarith [g0 l, g0 (-l)]
    _ ≤ _ := by
        rw [lintegral_add_left ((hG l).const_mul _).ennreal_ofReal]
        refine (add_le_add (h1 l rfl) (h1 (-l) (by ring))).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Half of the neurons have the right sign and half of these are active. -/
theorem quarter_mass {v : Vec d} (hv : v ≠ 0) {σ : ℝ} (hσ : σ ≠ 0) :
    ∫ q, (if 0 < σ * q.1 ∧ 0 < ⟪q.2, v⟫_ℝ then q.1 ^ 2 else 0) ∂ν = (∫ q, q.1 ^ 2 ∂ν) / 4 := by
  have := h.prob
  set f : ℝ → ℝ → ℝ × Vec d → ℝ := fun r t q ↦ if 0 < r * q.1 ∧ 0 < t * ⟪q.2, v⟫_ℝ then q.1 ^ 2 else 0
  have hm : ∀ r t, Measurable (f r t) := fun r t ↦ by
    have := measurable_pattern r (t • v)
    simpa only [f, inner_smul_right] using this
  have hi : ∀ r t, Integrable (f r t) ν := fun r t ↦ h.sq_int.1.mono' (hm r t).aestronglyMeasurable
    (Eventually.of_forall fun q ↦ by
      simp only [f]; split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      · simpa using sq_nonneg q.1)
  have e1 : ∀ r t, ∫ q, f (-r) t q ∂ν = ∫ q, f r t q ∂ν := fun r t ↦ by
    conv_rhs => rw [← h.sign_symm]
    rw [integral_map (by fun_prop) (hm r t).aestronglyMeasurable]
    simp [f]
  have e2 : ∀ r t, ∫ q, f r (-t) q ∂ν = ∫ q, f r t q ∂ν := fun r t ↦ by
    conv_rhs => rw [← h.rotation (LinearIsometryEquiv.neg ℝ)]
    rw [integral_map (by fun_prop) (hm r t).aestronglyMeasurable]
    simp [f]
  have e3 : ∫ q, q.1 ^ 2 ∂ν = ∫ q, (f σ 1 q + f (-σ) 1 q + (f σ (-1) q + f (-σ) (-1) q)) ∂ν := by
    apply integral_congr_ae
    have h0 : ∀ᵐ q ∂ν, ⟪q.2, v⟫_ℝ ≠ 0 := by rw [ae_iff]; simpa using h.hyperplane_null hv
    filter_upwards [h0, h.fst_ne] with q h1 h2
    have h3 : σ * q.1 ≠ 0 := mul_ne_zero hσ h2
    rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h3 with b | b <;>
      simp [f, a, b, a.le, b.le, a.not_gt, b.not_gt]
  have i1 : ∀ t, Integrable (fun q ↦ f σ t q + f (-σ) t q) ν := fun t ↦ (hi _ _).add (hi _ _)
  rw [integral_add (i1 1) (i1 (-1)), integral_add (hi _ _) (hi _ _),
    integral_add (hi _ _) (hi _ _), e1, e1, e2] at e3
  have e4 : ∫ q, (if 0 < σ * q.1 ∧ 0 < ⟪q.2, v⟫_ℝ then q.1 ^ 2 else 0) ∂ν = ∫ q, f σ 1 q ∂ν := by
    simp [f]
  rw [e4]; linarith

/-- Concentration of the mass active on each example. -/
theorem mass_conc {x : Fin n → Vec d} (hx : ∀ i, x i ≠ 0) {σ : ℝ} (hσ : σ ≠ 0) {t A : ℝ} (ht : 0 < t)
    (hA : A * max ((2 * (8 * K ^ 2) / t) ^ 2) (2 * (8 * K ^ 2) / t) ≤ p) (hA0 : 0 ≤ A) (hp : 0 < p) :
    initMeasure p ν {θ | ¬ ∀ i, |(1 / p) * ∑ j, (if 0 < σ * (θ j).1 ∧ 0 < ⟪(θ j).2, x i⟫_ℝ then (θ j).1 ^ 2
      else 0) - (∫ q, q.1 ^ 2 ∂ν) / 4| ≤ t} ≤ ENNReal.ofReal (n * (2 * Real.exp (-A))) := by
  have := h.prob
  have hK := h.K_pos
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  set m := (∫ q, q.1 ^ 2 ∂ν) / 4
  have hm0 : 0 ≤ m := div_nonneg (integral_nonneg fun q ↦ sq_nonneg _) (by norm_num)
  have hmK : m ≤ K ^ 2 / 4 := by have := h.sq_int.2; simp only [m]; linarith
  set g : Fin n → ℝ × Vec d → ℝ := fun i q ↦ if 0 < σ * q.1 ∧ 0 < ⟪q.2, x i⟫_ℝ then q.1 ^ 2 else 0
  have hg : ∀ i, Measurable (g i) := fun i ↦ measurable_pattern σ (x i)
  have hg0 : ∀ i q, 0 ≤ g i q ∧ g i q ≤ q.1 ^ 2 := fun i q ↦ by
    simp only [g]; split_ifs
    · exact ⟨sq_nonneg _, le_rfl⟩
    · exact ⟨le_rfl, sq_nonneg _⟩
  have hgi : ∀ i, Integrable (g i) ν := fun i ↦ h.sq_int.1.mono' (hg i).aestronglyMeasurable
    (Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 i q).1]; exact (hg0 i q).2)
  obtain ⟨x1, x2⟩ := h.exp_int
  -- exponential moment
  have hb : ∀ i q, Real.exp (|g i q - m| / (8 * K ^ 2)) ≤
      11 / 10 * (7 / 8 + 1 / 8 * Real.exp ((q.1 ^ 2 + ‖q.2‖ ^ 2) / K ^ 2)) := by
    intro i q
    set X := (q.1 ^ 2 + ‖q.2‖ ^ 2) / K ^ 2
    have a1 : |g i q - m| / (8 * K ^ 2) ≤ 1 / 32 + (7 / 8 * 0 + 1 / 8 * X) := by
      have : |g i q - m| ≤ q.1 ^ 2 + ‖q.2‖ ^ 2 + K ^ 2 / 4 := by
        rw [abs_le]; constructor <;> linarith [hg0 i q, sq_nonneg ‖q.2‖, sq_nonneg q.1]
      calc _ ≤ (q.1 ^ 2 + ‖q.2‖ ^ 2 + K ^ 2 / 4) / (8 * K ^ 2) := by gcongr
        _ = _ := by simp only [X]; field_simp; ring
    have a2 := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ X) (by norm_num : (0 : ℝ) ≤ 7 / 8)
      (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
    simp only [smul_eq_mul, Real.exp_zero, mul_one] at a2
    have a3 : Real.exp (1 / 32) ≤ 11 / 10 := by
      have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 32) (by norm_num) (by norm_num)
      exact this.trans (by norm_num)
    calc _ ≤ Real.exp (1 / 32) * Real.exp (7 / 8 * 0 + 1 / 8 * X) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 a1
      _ ≤ _ := by gcongr
  have hbi : Integrable (fun q : ℝ × Vec d ↦
      11 / 10 * (7 / 8 + 1 / 8 * Real.exp ((q.1 ^ 2 + ‖q.2‖ ^ 2) / K ^ 2))) ν :=
    ((integrable_const _).add (x1.const_mul _)).const_mul _
  have hi1 : ∀ i, Integrable (fun q ↦ Real.exp (|g i q - m| / (8 * K ^ 2))) ν := fun i ↦
    hbi.mono' (by have := hg i; fun_prop) (Eventually.of_forall fun q ↦ by
      rw [Real.norm_eq_abs, Real.abs_exp]; exact hb i q)
  have hi2 : ∀ i, ∫ q, Real.exp (|g i q - m| / (8 * K ^ 2)) ∂ν ≤ 2 := fun i ↦ by
    refine (integral_mono (hi1 i) hbi (hb i)).trans ?_
    rw [integral_const_mul, integral_add (integrable_const _) (x1.const_mul _), integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    linarith
  have h0 : ∀ i, ∫ q, (g i q - m) ∂ν = 0 := fun i ↦ by
    rw [integral_sub (hgi i) (integrable_const m)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, g]
    rw [h.quarter_mass (hx i) hσ, sub_self]
  have key : ∀ i, initMeasure p ν {θ | t * p ≤ |∑ j, (g i (θ j) - m)|} ≤ ENNReal.ofReal (2 * Real.exp (-A)) :=
    fun i ↦ bernstein ((hg i).sub_const m) (by positivity) (hi1 i) (hi2 i) (h0 i) ht hA hA0
  refine (measure_mono (t := ⋃ i, {θ : Params p d | t * p ≤ |∑ j, (g i (θ j) - m)|}) fun θ hθ ↦ ?_).trans
    ((measure_iUnion_le _).trans ?_)
  · simp only [mem_ofPred_eq, not_forall, not_le] at hθ
    obtain ⟨i, hi⟩ := hθ
    refine mem_iUnion.2 ⟨i, ?_⟩
    have e : ∑ j, (g i (θ j) - m) = p * ((1 / p) * ∑ j, g i (θ j) - m) := by
      rw [Finset.sum_sub_distrib]; simp; field_simp
    rw [mem_ofPred_eq, e, abs_mul, abs_of_pos hp', mul_comm]
    exact mul_le_mul_of_nonneg_left hi.le hp'.le
  · rw [tsum_fintype]
    refine (Finset.sum_le_sum fun i _ ↦ key i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]

end IsInitLaw
end ShallowRelu

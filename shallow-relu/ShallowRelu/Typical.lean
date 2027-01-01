import ShallowRelu.Extinction

/-! # Orthogonal inputs: Lemma 8 and Proposition 1 -/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped InnerProductSpace ENNReal

namespace ShallowRelu

variable {n p d : ℕ} {ν : Measure (ℝ × Vec d)} {K : ℝ}

namespace IsInitLaw
variable (h : IsInitLaw ν K)
include h

theorem lintegral_eq_of_norm_eq {v v' : Vec d} (hv : ‖v‖ = ‖v'‖) {F : ℝ × ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ q, F (⟪q.2, v⟫_ℝ, ‖q.2‖) ∂ν = ∫⁻ q, F (⟪q.2, v'⟫_ℝ, ‖q.2‖) ∂ν := by
  set O := (ℝ ∙ (v - v'))ᗮ.reflection
  have hO : O v = v' := Submodule.reflection_sub hv
  conv_rhs => rw [← h.rotation O]
  have hm : Measurable fun q : ℝ × Vec d ↦ F (⟪q.2, v'⟫_ℝ, ‖q.2‖) := by fun_prop
  rw [lintegral_map hm (by fun_prop)]
  simp only [← hO, O.inner_map_map, O.norm_map]

/-- The direction of `w` is sub-Gaussian with parameter `1/√d`: average over the sign vectors. -/
theorem direction_mgf (hd : 0 < d) (v : Vec d) (l : ℝ) :
    ∫⁻ q, ENNReal.ofReal (Real.exp (l * (⟪q.2, v⟫_ℝ / ‖q.2‖))) ∂ν ≤
      ENNReal.ofReal (Real.exp (l ^ 2 * ‖v‖ ^ 2 / (2 * d))) := by
  have := h.prob
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set ρ := ‖v‖ / √d
  have hρ : ρ ^ 2 = ‖v‖ ^ 2 / d := by rw [div_pow, Real.sq_sqrt hd'.le]
  set σ : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hσ : ∀ b, σ b ^ 2 = 1 := by intro b; cases b <;> simp [σ]
  set u : (Fin d → Bool) → Vec d := fun e ↦ WithLp.toLp 2 fun i ↦ ρ * σ (e i)
  have hu : ∀ e, ‖u e‖ = ‖v‖ := by
    intro e
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp only [u, Real.norm_eq_abs, sq_abs, mul_pow, hσ, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hρ]
    field_simp
  set F : ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.exp (l * (z.1 / z.2)))
  have hF : Measurable F := by fun_prop
  have h1 : ∀ e, ∫⁻ q, F (⟪q.2, u e⟫_ℝ, ‖q.2‖) ∂ν = ∫⁻ q, F (⟪q.2, v⟫_ℝ, ‖q.2‖) ∂ν :=
    fun e ↦ h.lintegral_eq_of_norm_eq (hu e) hF
  have hpt : ∀ w : Vec d, ∑ e, F (⟪w, u e⟫_ℝ, ‖w‖) ≤
      ENNReal.ofReal (2 ^ d * Real.exp (l ^ 2 * ‖v‖ ^ 2 / (2 * d))) := by
    intro w
    set c : Fin d → ℝ := fun i ↦ l * ρ * (w i / ‖w‖)
    have hc : ∑ i, c i ^ 2 ≤ l ^ 2 * ρ ^ 2 := by
      have e1 : ∑ i, c i ^ 2 = l ^ 2 * ρ ^ 2 * (‖w‖ ^ 2 / ‖w‖ ^ 2) := by
        rw [EuclideanSpace.norm_sq_eq w, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← EuclideanSpace.norm_sq_eq w]
        simp only [c, mul_pow, div_pow, Real.norm_eq_abs, sq_abs]
      rw [e1]
      exact mul_le_of_le_one_right (by positivity) (div_self_le_one _)
    have e2 : ∀ e : Fin d → Bool, Real.exp (l * (⟪w, u e⟫_ℝ / ‖w‖)) =
        ∏ i, Real.exp (σ (e i) * c i) := by
      intro e
      rw [← Real.exp_sum]
      congr 1
      simp only [PiLp.inner_apply, u, Finset.sum_div, Finset.mul_sum, c]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp; ring
    simp only [F]
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    simp_rw [e2]
    have e3 := (Finset.prod_univ_sum (fun _ : Fin d ↦ (Finset.univ : Finset Bool))
      (fun i b ↦ Real.exp (σ b * c i))).symm
    rw [Fintype.piFinset_univ] at e3
    rw [e3]
    calc ∏ i, ∑ b, Real.exp (σ b * c i) ≤ ∏ i, 2 * Real.exp (c i ^ 2 / 2) := by
          refine Finset.prod_le_prod₀
            (fun i _ ↦ Finset.sum_nonneg fun b _ ↦ (Real.exp_pos _).le) fun i _ ↦ ?_
          have := Real.cosh_le_exp_half_sq (c i)
          rw [Real.cosh_eq] at this
          simp [σ]
          linarith
      _ = 2 ^ d * Real.exp ((∑ i, c i ^ 2) / 2) := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_div]; simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          calc (∑ i, c i ^ 2) / 2 ≤ l ^ 2 * ρ ^ 2 / 2 := by gcongr
            _ = _ := by rw [hρ]; field_simp
  have h2 : (2 : ℝ≥0∞) ^ d * ∫⁻ q, F (⟪q.2, v⟫_ℝ, ‖q.2‖) ∂ν ≤
      2 ^ d * ENNReal.ofReal (Real.exp (l ^ 2 * ‖v‖ ^ 2 / (2 * d))) := by
    calc _ = ∑ e : Fin d → Bool, ∫⁻ q, F (⟪q.2, u e⟫_ℝ, ‖q.2‖) ∂ν := by simp [h1]
      _ = ∫⁻ q, ∑ e : Fin d → Bool, F (⟪q.2, u e⟫_ℝ, ‖q.2‖) ∂ν := by
          rw [lintegral_finsetSum _ fun e _ ↦ by fun_prop]
      _ ≤ ∫⁻ _, ENNReal.ofReal (2 ^ d * Real.exp (l ^ 2 * ‖v‖ ^ 2 / (2 * d))) ∂ν :=
          lintegral_mono fun q ↦ hpt q.2
      _ = _ := by
          rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (by norm_num)]
          norm_num
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 h2

theorem direction_tail (hd : 0 < d) (v : Vec d) {A : ℝ} (hA : 0 < A) :
    ν {q | ¬ |⟪q.2, v⟫_ℝ| ≤ ‖q.2‖ * (‖v‖ * √(2 * A / d))} ≤ ENNReal.ofReal (2 * Real.exp (-A)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  set τ := √(2 * A / d) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ2 : τ ^ 2 = 2 * A / d := Real.sq_sqrt (by positivity)
  set m := d * τ / ‖v‖
  have hm : 0 < m := by positivity
  have hmA : m * (‖v‖ * τ) = 2 * A := by
    calc m * (‖v‖ * τ) = d * τ ^ 2 := by simp only [m]; field_simp
      _ = _ := by rw [hτ2]; field_simp
  have hmA2 : m ^ 2 * ‖v‖ ^ 2 / (2 * d) = A := by
    calc _ = d * τ ^ 2 / 2 := by simp only [m]; field_simp
      _ = _ := by rw [hτ2]; field_simp
  have side : ∀ l : ℝ, l ^ 2 = m ^ 2 → ν {q | 2 * A ≤ l * (⟪q.2, v⟫_ℝ / ‖q.2‖)} ≤
      ENNReal.ofReal (Real.exp (-A)) := by
    intro l hl
    have h2 : {q : ℝ × Vec d | 2 * A ≤ l * (⟪q.2, v⟫_ℝ / ‖q.2‖)} ⊆
        {q | ENNReal.ofReal (Real.exp (2 * A)) ≤
          ENNReal.ofReal (Real.exp (l * (⟪q.2, v⟫_ℝ / ‖q.2‖)))} := fun q hq ↦
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hq)
    refine (measure_mono h2).trans ((meas_ge_le_lintegral_div (by fun_prop)
      (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top).trans ?_)
    refine (ENNReal.div_le_div_right (h.direction_mgf hd v l) _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub, hl, hmA2]
    apply le_of_eq; congr 2; ring
  have hsub : {q : ℝ × Vec d | ¬ |⟪q.2, v⟫_ℝ| ≤ ‖q.2‖ * (‖v‖ * τ)} ⊆
      {q | 2 * A ≤ m * (⟪q.2, v⟫_ℝ / ‖q.2‖)} ∪ {q | 2 * A ≤ (-m) * (⟪q.2, v⟫_ℝ / ‖q.2‖)} := by
    intro q hq
    simp only [mem_ofPred_eq, not_le, mem_union] at hq ⊢
    have hw : 0 < ‖q.2‖ := by
      rcases (norm_nonneg q.2).eq_or_lt with h0 | h0
      · have h3 := norm_eq_zero.1 h0.symm
        simp [h3] at hq
      · exact h0
    have h3 : ‖v‖ * τ ≤ |⟪q.2, v⟫_ℝ / ‖q.2‖| := by
      rw [abs_div, abs_norm, le_div_iff₀ hw]; linarith
    rw [← hmA]
    rcases le_abs.1 h3 with h4 | h4
    · left; gcongr
    · right; rw [neg_mul, ← mul_neg]; gcongr
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul (Real.exp (-A)), ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact add_le_add (side _ rfl) (side _ (by ring))

theorem norm_tail (A : ℝ) :
    ν {q | ¬ ‖q.2‖ ^ 2 ≤ K ^ 2 * A} ≤ ENNReal.ofReal (2 * Real.exp (-A)) := by
  have hK := h.K_pos
  have h2 : {q : ℝ × Vec d | ¬ ‖q.2‖ ^ 2 ≤ K ^ 2 * A} ⊆ {q | ENNReal.ofReal (Real.exp A) ≤
      ENNReal.ofReal (Real.exp ((q.1 ^ 2 + ‖q.2‖ ^ 2) / K ^ 2))} := by
    intro q hq
    simp only [mem_ofPred_eq, not_le] at hq ⊢
    apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.2
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg q.1]
  refine (measure_mono h2).trans ((meas_ge_le_lintegral_div (by fun_prop)
    (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right h.subgaussian _).trans ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _),
    Real.exp_neg, div_eq_mul_inv]

/-- An event of one neuron, for all neurons. -/
theorem forall_le {P : ℝ × Vec d → Prop} {δ : ℝ} 
    (hP : ν {q | ¬ P q} ≤ ENNReal.ofReal δ) :
    initMeasure p ν {θ | ¬ ∀ j, P (θ j)} ≤ ENNReal.ofReal (p * δ) := by
  have := h.prob
  have hsub : {θ : Params p d | ¬ ∀ j, P (θ j)} ⊆ ⋃ j, Function.eval j ⁻¹' {q | ¬ P q} := by
    intro θ hθ
    simp only [mem_ofPred_eq, not_forall] at hθ
    exact mem_iUnion.2 hθ
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  have h1 : ∀ j, initMeasure p ν (Function.eval j ⁻¹' {q | ¬ P q}) ≤ ENNReal.ofReal δ := by
    intro j
    refine le_trans ?_ hP
    have hmp := measurePreserving_eval (fun _ : Fin p ↦ ν) j
    calc _ ≤ (Measure.map (Function.eval j) (initMeasure p ν)) {q | ¬ P q} :=
          Measure.le_map_apply hmp.measurable.aemeasurable _
      _ = _ := congrArg (fun m : Measure (ℝ × Vec d) ↦ m {q | ¬ P q}) hmp.map_eq
  refine (Finset.sum_le_sum fun j _ ↦ h1 j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]

/-- Typical initializations: the mean of `aⱼ² + ‖wⱼ‖²` is bounded and all activations are of order
`1/√d` up to logarithms. -/
theorem typical (hn : 0 < n) (hp : 0 < p) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {x : Fin n → Vec d} {Cx : ℝ} (hx : ∀ i, ‖x i‖ ≤ Cx) :
    initMeasure p ν {θ | ¬ ((1 / p) * ∑ j, ((θ j).1 ^ 2 + ‖(θ j).2‖ ^ 2) ≤
        K ^ 2 * (2 + Real.log (1 / ε) / p) ∧ ∀ j i, |⟪(θ j).2, x i⟫_ℝ| ≤
        √(K ^ 2 * Real.log (6 * p / ε)) * (Cx * √(2 * Real.log (6 * n * p / ε) / d)))} ≤
      ENNReal.ofReal ε := by
  have := h.prob
  have hK := h.K_pos
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hCx : 0 ≤ Cx := (norm_nonneg _).trans (hx ⟨0, hn⟩)
  set A₁ := Real.log (6 * p / ε)
  set A₂ := Real.log (6 * n * p / ε)
  have hA₂ : 0 < A₂ := by
    apply Real.log_pos
    rw [one_lt_div hε]
    nlinarith
  -- the mean
  have e1 : initMeasure p ν {θ | p * Real.log 2 + Real.log (3 / ε) ≤
      ∑ j, ((θ j).1 ^ 2 + ‖(θ j).2‖ ^ 2) / K ^ 2} ≤ ENNReal.ofReal (ε / 3) := by
    refine (chernoff_pi (g := fun q : ℝ × Vec d ↦ (q.1 ^ 2 + ‖q.2‖ ^ 2) / K ^ 2) h.exp_int.1
      h.exp_int.2 _).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [neg_add, Real.exp_add, ← Real.log_pow, Real.exp_neg, Real.exp_neg, Real.exp_log (by positivity),
      Real.exp_log (by positivity)]
    field_simp
  -- the norms
  have e2 : initMeasure p ν {θ | ¬ ∀ j, ‖(θ j).2‖ ^ 2 ≤ K ^ 2 * A₁} ≤ ENNReal.ofReal (ε / 3) := by
    refine (h.forall_le (h.norm_tail A₁)).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp; norm_num
  -- the directions
  have e3 : ν {q | ¬ ∀ i, |⟪q.2, x i⟫_ℝ| ≤ ‖q.2‖ * (‖x i‖ * √(2 * A₂ / d))} ≤
      ENNReal.ofReal (n * (2 * Real.exp (-A₂))) := by
    have hsub : {q : ℝ × Vec d | ¬ ∀ i, |⟪q.2, x i⟫_ℝ| ≤ ‖q.2‖ * (‖x i‖ * √(2 * A₂ / d))} ⊆
        ⋃ i, {q | ¬ |⟪q.2, x i⟫_ℝ| ≤ ‖q.2‖ * (‖x i‖ * √(2 * A₂ / d))} := by
      intro q hq
      simp only [mem_ofPred_eq, not_forall] at hq
      exact mem_iUnion.2 hq
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    rw [tsum_fintype]
    refine (Finset.sum_le_sum fun i _ ↦ h.direction_tail hd (x i) hA₂).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
  have e4 := (h.forall_le (p := p) e3).trans
    (ENNReal.ofReal_le_ofReal (show p * (n * (2 * Real.exp (-A₂))) ≤ ε / 3 by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      apply le_of_eq; field_simp; norm_num))
  refine (measure_mono (t := ({θ | p * Real.log 2 + Real.log (3 / ε) ≤
      ∑ j, ((θ j).1 ^ 2 + ‖(θ j).2‖ ^ 2) / K ^ 2} ∪ {θ | ¬ ∀ j, ‖(θ j).2‖ ^ 2 ≤ K ^ 2 * A₁}) ∪
      {θ | ¬ ∀ j, ∀ i, |⟪(θ j).2, x i⟫_ℝ| ≤ ‖(θ j).2‖ * (‖x i‖ * √(2 * A₂ / d))}) ?_).trans ?_
  · intro θ hθ
    by_contra hno
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_le] at hno
    obtain ⟨⟨h1, h2⟩, h3⟩ := hno
    refine hθ ⟨?_, fun j i ↦ (h3 j i).trans ?_⟩
    · rw [← Finset.sum_div, div_lt_iff₀ (by positivity)] at h1
      have h4 : Real.log (3 / ε) = Real.log 3 + Real.log (1 / ε) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
      have h5 : Real.log 2 + Real.log 3 ≤ 2 := by
        rw [← Real.log_mul (by norm_num) (by norm_num), Real.log_le_iff_le_exp (by norm_num)]
        have h6 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h6]
        nlinarith [Real.exp_one_gt_d9]
      have h7 : Real.log 3 ≤ p * Real.log 3 := le_mul_of_one_le_left (Real.log_nonneg (by norm_num)) hp'
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      calc _ ≤ (p * Real.log 2 + Real.log (3 / ε)) * K ^ 2 := h1.le
        _ ≤ (p * 2 + Real.log (1 / ε)) * K ^ 2 := by
            have h8 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ p)
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [h4]; linarith
        _ = _ := by field_simp
    · gcongr
      · exact Real.le_sqrt_of_sq_le (h2 j)
      · exact hx i
  · refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
      (add_le_add e1 e2)) e4).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply le_of_eq; congr 1; ring

end IsInitLaw

theorem maxActivation_le [Nonempty (Fin n)] [Nonempty (Fin p)] {x : Fin n → Vec d} {θ : Params p d}
    {U : ℝ} (h : ∀ j i, |⟪(θ j).2, x i⟫_ℝ| ≤ U) : maxActivation x θ ≤ U :=
  ciSup_le fun ji ↦ (relu_le_abs _).trans (h ji.1 ji.2)

theorem le_maxActivation (x : Fin n → Vec d) (θ : Params p d) (j : Fin p) (i : Fin n) :
    relu ⟪(θ j).2, x i⟫_ℝ ≤ maxActivation x θ :=
  le_ciSup (f := fun ji : Fin p × Fin n ↦ relu ⟪(θ ji.1).2, x ji.2⟫_ℝ)
    (Set.finite_range _).bddAbove (j, i)

/-- The event on which Lemma 8 and Proposition 1 hold. -/
theorem good_start (Cx η G Δ K : ℝ) (hη : 0 < η) (hG : 0 < G) : ∃ κ > 0,
    ∀ (n p d : ℕ) (ν : Measure (ℝ × Vec d)) (x : Fin n → Vec d) (ε : ℝ),
      0 < n → 0 < p → 0 < ε → ε ≤ 1 → IsInitLaw ν K → (∀ᵐ q ∂ν, Δ ≤ q.1 ^ 2 - ‖q.2‖ ^ 2) →
      (∀ i, ‖x i‖ ≤ Cx) → κ * extinctionDim n p ε ≤ d →
      initMeasure p ν {θ | ¬ ((∀ j, Δ ≤ (θ j).1 ^ 2 - ‖(θ j).2‖ ^ 2) ∧
        (1 / p) * ∑ j, ((θ j).1 ^ 2 + ‖(θ j).2‖ ^ 2) ≤ K ^ 2 * (2 + Real.log (1 / ε) / p) ∧
        √n * maxActivation x θ ≤ η ∧
        maxActivation x θ * (1 + G * ((1 / p) * ∑ j, ((θ j).1 ^ 2 + ‖(θ j).2‖ ^ 2))) ≤ η)} ≤
        ENNReal.ofReal ε := by
  set S := 18 * K ^ 2 * Cx ^ 2
  set c := 1 + 8 * (1 + G * K ^ 2) ^ 2
  have hc1 : 1 ≤ c := by simp only [c]; nlinarith [sq_nonneg (1 + G * K ^ 2)]
  refine ⟨(1 + S) * c / η ^ 2, by positivity, fun n p d ν x ε hn hp hε hε1 h hΔ hx hdim ↦ ?_⟩
  have := h.prob
  have hK := h.K_pos
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hCx : 0 ≤ Cx := (norm_nonneg _).trans (hx ⟨0, hn⟩)
  set q := Real.log (1 / ε) / p
  have hq : 0 ≤ q := div_nonneg (Real.log_nonneg ((one_le_div hε).2 hε1)) (by linarith)
  set L₁ := Real.log (2 * p / ε)
  set L₂ := Real.log (2 * n * p / ε)
  have hz : ∀ z : ℝ, 2 ≤ z → 0 < Real.log z ∧ Real.log (3 * z) ≤ 3 * Real.log z := by
    intro z hz
    refine ⟨Real.log_pos (by linarith), ?_⟩
    rw [show 3 * Real.log z = Real.log (z ^ 3) by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by linarith)
    nlinarith [mul_le_mul hz hz (by norm_num) (by linarith)]
  have h1p : 2 ≤ 2 * p / ε := by rw [le_div_iff₀ hε]; nlinarith
  have h1n : 2 ≤ 2 * n * p / ε := by
    rw [le_div_iff₀ hε]; nlinarith [mul_le_mul hn' hp' (by norm_num) (by linarith)]
  obtain ⟨hL₁, h6p⟩ := hz _ h1p
  obtain ⟨hL₂, h6n⟩ := hz _ h1n
  rw [show 3 * (2 * p / ε) = 6 * p / ε by ring] at h6p
  rw [show 3 * (2 * n * p / ε) = 6 * n * p / ε by ring] at h6n
  have hE : 0 < extinctionDim n p ε := by
    unfold extinctionDim
    have : (0 : ℝ) < n + (Real.log (1 / ε) / p) ^ 2 := by positivity
    positivity
  have hd' : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hdim
  have hd : 0 < d := by exact_mod_cast hd'
  set U := √(K ^ 2 * Real.log (6 * p / ε)) * (Cx * √(2 * Real.log (6 * n * p / ε) / d))
  have hU0 : 0 ≤ U := by positivity
  have hU : U ^ 2 * ((n + q ^ 2) * c) ≤ η ^ 2 := by
    have a1 : 0 ≤ Real.log (6 * p / ε) := Real.log_nonneg (by
      rw [one_le_div hε]; nlinarith)
    have a2 : 0 ≤ Real.log (6 * n * p / ε) := Real.log_nonneg (by
      rw [one_le_div hε]; nlinarith [mul_le_mul hn' hp' (by norm_num) (by linarith)])
    have a3 : U ^ 2 ≤ S * (L₁ * L₂) / d := by
      calc U ^ 2 = K ^ 2 * Real.log (6 * p / ε) * (Cx ^ 2 * (2 * Real.log (6 * n * p / ε) / d)) := by
            simp only [U]
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        _ ≤ K ^ 2 * (3 * L₁) * (Cx ^ 2 * (2 * (3 * L₂) / d)) := by gcongr
        _ = _ := by simp only [S]; ring
    have a4 : (1 + S) * (c * ((n + q ^ 2) * L₁ * L₂)) ≤ η ^ 2 * d := by
      have := hdim
      unfold extinctionDim at this
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
      linarith
    have a5 : 0 ≤ (n + q ^ 2) * c := by positivity
    calc U ^ 2 * ((n + q ^ 2) * c) ≤ S * (L₁ * L₂) / d * ((n + q ^ 2) * c) := by gcongr
      _ = S * (c * ((n + q ^ 2) * L₁ * L₂)) / d := by ring
      _ ≤ (1 + S) * (c * ((n + q ^ 2) * L₁ * L₂)) / d := by gcongr; linarith
      _ ≤ η ^ 2 := by rw [div_le_iff₀ hd']; exact a4
  have hsub : {θ : Params p d | ¬ ((∀ j, Δ ≤ (θ j).1 ^ 2 - ‖(θ j).2‖ ^ 2) ∧
        (1 / p) * ∑ j, ((θ j).1 ^ 2 + ‖(θ j).2‖ ^ 2) ≤ K ^ 2 * (2 + q) ∧
        √n * maxActivation x θ ≤ η ∧
        maxActivation x θ * (1 + G * ((1 / p) * ∑ j, ((θ j).1 ^ 2 + ‖(θ j).2‖ ^ 2))) ≤ η)} ⊆
      {θ | ¬ ((1 / p) * ∑ j, ((θ j).1 ^ 2 + ‖(θ j).2‖ ^ 2) ≤ K ^ 2 * (2 + q) ∧
        ∀ j i, |⟪(θ j).2, x i⟫_ℝ| ≤ U)} ∪ {θ | ¬ ∀ j, Δ ≤ (θ j).1 ^ 2 - ‖(θ j).2‖ ^ 2} := by
    intro θ hθ
    by_contra hno
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hno
    obtain ⟨⟨h1, h2⟩, h3⟩ := hno
    have hM := maxActivation_le h2
    refine hθ ⟨h3, h1, ?_, ?_⟩
    · refine (mul_le_mul_of_nonneg_left hM (Real.sqrt_nonneg _)).trans ?_
      apply le_of_sq_le_sq _ hη.le
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      refine le_trans ?_ hU
      have : (n : ℝ) ≤ (n + q ^ 2) * c := by nlinarith [sq_nonneg q]
      nlinarith [sq_nonneg U]
    · have h4 : 1 + G * ((1 / p) * ∑ j, ((θ j).1 ^ 2 + ‖(θ j).2‖ ^ 2)) ≤
          (1 + G * K ^ 2) * (2 + q) := by
        calc _ ≤ 1 + G * (K ^ 2 * (2 + q)) := by gcongr
          _ ≤ _ := by nlinarith
      refine (mul_le_mul hM h4 (by positivity) hU0).trans ?_
      apply le_of_sq_le_sq _ hη.le
      refine le_trans ?_ hU
      rw [mul_pow]
      gcongr
      have h5 : (2 + q) ^ 2 ≤ 8 * (n + q ^ 2) := by nlinarith [sq_nonneg (q - 2)]
      calc ((1 + G * K ^ 2) * (2 + q)) ^ 2 = (1 + G * K ^ 2) ^ 2 * (2 + q) ^ 2 := mul_pow _ _ _
        _ ≤ (1 + G * K ^ 2) ^ 2 * (8 * (n + q ^ 2)) := by gcongr
        _ ≤ _ := by simp only [c]; nlinarith [sq_nonneg q]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [ae_init (P := fun q ↦ Δ ≤ q.1 ^ 2 - ‖q.2‖ ^ 2) hΔ, add_zero]
  exact h.typical hn hp hd hε hε1 hx

section Deterministic
variable {cx Cx cy Cy Δ : ℝ} {x : Fin n → Vec d} {y : Fin n → ℝ} {θ : ℝ → Params p d}
  {s : ℝ → Fin p → Fin n → ℝ}

/-- On the event of `good_start`, the network stays small up to the time of Lemma 8, when the wrong neurons
are extinct. -/
theorem small_and_extinct_of_good (h : IsGradientFlow x y θ s) (hr : NoReactivation x θ) (hn : 0 < n)
    (hp : 0 < p) (hΔ : 0 < Δ) (hd : DataBounds x y cx Cx cy Cy) (ho : OrthogonalInputs x)
    (h1 : ∀ j, Δ ≤ (θ 0 j).1 ^ 2 - ‖(θ 0 j).2‖ ^ 2)
    (h2 : √n * maxActivation x (θ 0) ≤ cy * cx ^ 2 * √Δ / (6 * Cy * Cx))
    (h3 : maxActivation x (θ 0) * (1 + (1 + 12 * Cy * Cx ^ 2 / (cy * cx ^ 2 * √Δ)) *
      ((1 / p) * ∑ j, ((θ 0 j).1 ^ 2 + ‖(θ 0 j).2‖ ^ 2))) ≤ cy / 4) :
    (∀ t ∈ Icc 0 (2 * n / (cy * cx ^ 2 * √Δ) * maxActivation x (θ 0)), ∀ i,
      |network (θ t) (x i)| < cy / 2) ∧
    ∀ j i, (0 < (θ 0 j).1 * y i → relu ⟪(θ 0 j).2, x i⟫_ℝ ≤
        relu ⟪(θ (2 * n / (cy * cx ^ 2 * √Δ) * maxActivation x (θ 0)) j).2, x i⟫_ℝ) ∧
      ((θ 0 j).1 * y i < 0 →
        ⟪(θ (2 * n / (cy * cx ^ 2 * √Δ) * maxActivation x (θ 0)) j).2, x i⟫_ℝ ≤ 0) := by
  have i : Fin n := ⟨0, hn⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hcx := hd.cx_pos
  have hcy := hd.cy_pos
  have hCy : 0 < Cy := hcy.trans_le ((hd.le_abs i).trans (hd.abs_le i))
  have hCx : 0 < Cx := hcx.trans_le ((hd.le_norm i).trans (hd.norm_le i))
  set M := maxActivation x (θ 0)
  have hM : ∀ j i, relu ⟪(θ 0 j).2, x i⟫_ℝ ≤ M := le_maxActivation x (θ 0)
  have hM0 : 0 ≤ M := (relu_nonneg _).trans (hM ⟨0, hp⟩ i)
  set D := cy * cx ^ 2 * √Δ
  have hD : 0 < D := by positivity
  set T := 2 * n / D * M
  have hT : 0 ≤ T := by positivity
  have hb : ∀ j, ‖(θ 0 j).2‖ ≤ |(θ 0 j).1| := fun j ↦ by
    apply abs_le_of_sq_le_sq' _ (abs_nonneg _) |>.2
    rw [sq_abs]; linarith [h1 j]
  have hsmall := h.network_small ho hd hb hM hT (by
    rw [Fintype.card_fin]
    have hsn : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
    calc 3 * Cy * Cx / √n * T = 6 * Cy * Cx / D * (√n * M) := by
          simp only [T]; field_simp; rw [hsn]; ring
      _ ≤ 6 * Cy * Cx / D * (D / (6 * Cy * Cx)) := by gcongr
      _ = 1 := by field_simp) (by
    rw [Fintype.card_fin]
    set c := 12 * Cy * Cx ^ 2 / D
    have hc : 0 ≤ c := by positivity
    have e : 3 * Cy * Cx ^ 2 / n * T = c / 2 * M := by simp only [T, c]; field_simp; ring
    rw [e]
    have e2 : (1 / (p : ℝ)) * ∑ j, 2 * |(θ 0 j).1| * (M + c / 2 * M * |(θ 0 j).1|) ≤
        M * (1 + (1 + c) * ((1 / p) * ∑ j, ((θ 0 j).1 ^ 2 + ‖(θ 0 j).2‖ ^ 2))) := by
      calc _ ≤ (1 / (p : ℝ)) * ∑ j, (M + M * (1 + c) * ((θ 0 j).1 ^ 2 + ‖(θ 0 j).2‖ ^ 2)) := by
            gcongr with j
            have a1 : 2 * |(θ 0 j).1| ≤ 1 + (θ 0 j).1 ^ 2 := by
              nlinarith [sq_nonneg (|(θ 0 j).1| - 1), sq_abs (θ 0 j).1]
            have a2 : 0 ≤ M * (1 + c) * ‖(θ 0 j).2‖ ^ 2 := by positivity
            calc _ = 2 * |(θ 0 j).1| * M + c * M * |(θ 0 j).1| ^ 2 := by ring
              _ ≤ (1 + (θ 0 j).1 ^ 2) * M + c * M * (θ 0 j).1 ^ 2 := by rw [sq_abs]; gcongr
              _ ≤ _ := by linarith
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
    linarith)
  refine ⟨hsmall, fun j i ↦ ?_⟩
  refine h.extinction ho hr hd (Real.sqrt_pos.2 hΔ) (fun j ↦ by rw [Real.sq_sqrt hΔ.le]; exact h1 j)
    hT hM ?_ hsmall j i
  rw [Fintype.card_fin]
  apply le_of_eq
  simp only [T, D]; field_simp

/-- On the event of `good_start`, the wrong neurons are extinct at the time of Lemma 8. -/
theorem extinct_of_good (h : IsGradientFlow x y θ s) (hr : NoReactivation x θ) (hn : 0 < n)
    (hp : 0 < p) (hΔ : 0 < Δ) (hd : DataBounds x y cx Cx cy Cy) (ho : OrthogonalInputs x)
    (h1 : ∀ j, Δ ≤ (θ 0 j).1 ^ 2 - ‖(θ 0 j).2‖ ^ 2)
    (h2 : √n * maxActivation x (θ 0) ≤ cy * cx ^ 2 * √Δ / (6 * Cy * Cx))
    (h3 : maxActivation x (θ 0) * (1 + (1 + 12 * Cy * Cx ^ 2 / (cy * cx ^ 2 * √Δ)) *
      ((1 / p) * ∑ j, ((θ 0 j).1 ^ 2 + ‖(θ 0 j).2‖ ^ 2))) ≤ cy / 4) :
    ∀ j i, (0 < (θ 0 j).1 * y i → relu ⟪(θ 0 j).2, x i⟫_ℝ ≤
        relu ⟪(θ (2 * n / (cy * cx ^ 2 * √Δ) * maxActivation x (θ 0)) j).2, x i⟫_ℝ) ∧
      ((θ 0 j).1 * y i < 0 →
        ⟪(θ (2 * n / (cy * cx ^ 2 * √Δ) * maxActivation x (θ 0)) j).2, x i⟫_ℝ ≤ 0) :=
  (small_and_extinct_of_good h hr hn hp hΔ hd ho h1 h2 h3).2

end Deterministic

theorem lemma8 : Lemma8 := by
  intro cx Cx cy Cy Δ K hcx hcy hx hy hΔ hK
  have hCx : 0 < Cx := hcx.trans_le hx
  have hCy : 0 < Cy := hcy.trans_le hy
  obtain ⟨κ, hκ, hgood⟩ := good_start Cx (min (cy * cx ^ 2 * √Δ / (6 * Cy * Cx)) (cy / 4))
    (1 + 12 * Cy * Cx ^ 2 / (cy * cx ^ 2 * √Δ)) Δ K (by positivity) (by positivity)
  refine ⟨κ, hκ, fun n p d ν x y ε hn hp hε hε1 h hΔν hd ho hdim ↦ ?_⟩
  refine le_trans (measure_mono fun θ₀ hθ ↦ ?_) (hgood n p d ν x ε hn hp hε hε1 h hΔν hd.norm_le hdim)
  rw [mem_ofPred_eq] at hθ ⊢
  refine mt (fun hg ↦ ?_) hθ
  rintro θ s hf hr rfl
  exact extinct_of_good hf hr hn hp hΔ hd ho hg.1 (hg.2.2.1.trans (min_le_left _ _))
    (hg.2.2.2.trans (min_le_right _ _))

theorem proposition1 : Proposition1 := by
  intro cx Cx cy Cy Δ K hcx hcy hx hy hΔ hK
  have hCx : 0 < Cx := hcx.trans_le hx
  have hCy : 0 < Cy := hcy.trans_le hy
  set η := min (cy * cx ^ 2 * √Δ / (6 * Cy * Cx)) (cy / 4)
  have hη : 0 < η := by positivity
  obtain ⟨κ, hκ, hgood⟩ := good_start Cx η (1 + 12 * Cy * Cx ^ 2 / (cy * cx ^ 2 * √Δ)) Δ K hη
    (by positivity)
  set c₁ := 2 / (cy * cx ^ 2 * √Δ) * η
  set c₂ := 4 * Cx ^ 2 * Cy / cx
  set c₃ := 4 * Cx ^ 2 * K ^ 2
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hc₃ : 0 < c₃ := by positivity
  refine ⟨κ + c₁ + c₂ + c₃, by positivity, fun n p d ν x y ε hn hp hε hε1 h hΔν hd ho hdim ↦ ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hE : 0 ≤ extinctionDim n p ε := by
    unfold extinctionDim
    have a1 : 0 ≤ Real.log (2 * p / ε) := Real.log_nonneg (by rw [one_le_div hε]; linarith)
    have a2 : 0 ≤ Real.log (2 * n * p / ε) := Real.log_nonneg (by
      rw [one_le_div hε]; nlinarith [mul_le_mul hn' hp' (by norm_num) (by linarith)])
    positivity
  refine le_trans (measure_mono fun θ₀ hθ ↦ ?_) (hgood n p d ν x ε hn hp hε hε1 h hΔν hd.norm_le
    (le_trans (mul_le_mul_of_nonneg_right (by linarith) hE) hdim))
  rw [mem_ofPred_eq] at hθ ⊢
  refine mt (fun hg ↦ ?_) hθ
  rintro θ s hf hr rfl t ht hL
  obtain ⟨g1, g2, g3, g4⟩ := hg
  set T := 2 * n / (cy * cx ^ 2 * √Δ) * maxActivation x (θ 0) with hTdef
  have hM0 : 0 ≤ maxActivation x (θ 0) :=
    (relu_nonneg _).trans (le_maxActivation x (θ 0) ⟨0, hp⟩ ⟨0, hn⟩)
  have hT0 : 0 ≤ T := by positivity
  have hTt : T ≤ t := by
    have h1 : maxActivation x (θ 0) ≤ η :=
      (le_mul_of_one_le_left hM0 (Real.one_le_sqrt.2 hn')).trans g3
    calc T ≤ 2 * n / (cy * cx ^ 2 * √Δ) * η := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = c₁ * n := by simp only [c₁]; ring
      _ ≤ (κ + c₁ + c₂ + c₃) * n := by gcongr; linarith
      _ ≤ t := ht
  have hext := extinct_of_good hf hr hn hp hΔ hd ho g1 (g3.trans (min_le_left _ _))
    (g4.trans (min_le_right _ _))
  have hb : ∀ j, ‖(θ 0 j).2‖ ≤ |(θ 0 j).1| := fun j ↦ by
    apply abs_le_of_sq_le_sq' _ (abs_nonneg _) |>.2
    rw [sq_abs]; linarith [g1 j]
  set R := ⨆ i, |1 - residual x y (θ t) i / y i|
  have hR : ∀ i, |1 - residual x y (θ t) i / y i| ≤ R := fun i ↦
    le_ciSup (f := fun i ↦ |1 - residual x y (θ t) i / y i|) (Set.finite_range _).bddAbove i
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR ⟨0, hn⟩)
  have hH : ∀ i, |network (θ t) (x i)| ≤ Cy * R := by
    intro i
    have hyi : y i ≠ 0 := fun h0 ↦ by
      have := hd.le_abs i; rw [h0, abs_zero] at this; linarith
    have : network (θ t) (x i) = y i * (1 - residual x y (θ t) i / y i) := by
      rw [residual]; field_simp; ring
    rw [this, abs_mul]
    gcongr
    · exact hd.abs_le i
    · exact hR i
  have key := hf.curvature_le_of_extinct ho hp hd hb (hT0.trans hTt)
    (fun j i hji ↦ hr j i T t hT0 hTt ((hext j i).2 hji)) hH hL
  rw [Fintype.card_fin] at key
  refine key.trans ?_
  have e1 : 2 / (n : ℝ) * Cx ^ 2 * (2 * (√(n * p) * (Cy * R) / cx)) = c₂ * √(p / n) * R := by
    have : √(n * p : ℝ) = n * √(p / n) := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ n), ← Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by linarith : (0 : ℝ) ≤ n)]
      congr 1; field_simp
    rw [this]; simp only [c₂]; generalize √((p : ℝ) / n) = r; field_simp; ring
  have e2 : 2 / (n : ℝ) * Cx ^ 2 * (K ^ 2 * (2 + Real.log (1 / ε) / p)) ≤
      c₃ / n * (1 + Real.log (1 / ε) / p) := by
    have : 0 ≤ Real.log (1 / ε) / p := by positivity
    calc _ = 2 * Cx ^ 2 * K ^ 2 / n * (2 + Real.log (1 / ε) / p) := by ring
      _ ≤ 2 * Cx ^ 2 * K ^ 2 / n * (2 * (1 + Real.log (1 / ε) / p)) := by gcongr; linarith
      _ = _ := by simp only [c₃]; ring
  have hq : 0 ≤ Real.log (1 / ε) / p := by positivity
  calc _ = 2 / (n : ℝ) * Cx ^ 2 * ((1 / p) * ∑ j, ((θ 0 j).1 ^ 2 + ‖(θ 0 j).2‖ ^ 2)) +
        2 / (n : ℝ) * Cx ^ 2 * (2 * (√(n * p) * (Cy * R) / cx)) := by ring
    _ ≤ 2 / (n : ℝ) * Cx ^ 2 * (K ^ 2 * (2 + Real.log (1 / ε) / p)) + c₂ * √(p / n) * R := by
        rw [e1]; gcongr
    _ ≤ c₃ / n * (1 + Real.log (1 / ε) / p) + c₂ * √(p / n) * R := by gcongr
    _ ≤ (κ + c₁ + c₂ + c₃) / n * (1 + Real.log (1 / ε) / p) +
        (κ + c₁ + c₂ + c₃) * √(p / n) * R := by gcongr <;> linarith
    _ = _ := by ring

end ShallowRelu

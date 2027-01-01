import ShallowRelu.ClassFlow

/-!
# Growth: the examples of a class are fitted together

All neurons of a class grow at almost the same rate, if each of them is active on about half of the class. Then the
ratios `h(xᵢ)/yᵢ` stay close to each other until they are close to `1`.
-/

open MeasureTheory Filter Topology Set
open scoped Classical

set_option linter.unusedSectionVars false

namespace ShallowRelu

theorem clock_contDiff {g : ℝ → ℝ} (hg : Continuous g) (a : ℝ) : ContDiff ℝ 1 fun t ↦ ∫ v in a..t, g v := by
  have hd : ∀ t, HasDerivAt (fun t ↦ ∫ v in a..t, g v) (g t) t := fun t ↦
    (hg.integral_hasStrictDerivAt a t).hasDerivAt
  rw [contDiff_one_iff_deriv]
  exact ⟨fun t ↦ (hd t).differentiableAt, by rw [funext fun t ↦ (hd t).deriv]; exact hg⟩

theorem clock_hasDerivAt {g : ℝ → ℝ} (hg : Continuous g) (a t : ℝ) :
    HasDerivAt (fun t ↦ ∫ v in a..t, g v) (g t) t := (hg.integral_hasStrictDerivAt a t).hasDerivAt

/-- Comparison for the system `α' = λ γ`, `γ' = λ α`. -/
theorem coop {α γ L l : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c) (h1 : AbsolutelyContinuousOnInterval α a c)
    (h2 : AbsolutelyContinuousOnInterval γ a c) (hL : ContDiff ℝ 1 L) (hd : ∀ t, HasDerivAt L (l t) t)
    (hl : ∀ t ∈ Icc a c, 0 ≤ l t)
    (h : ∀ᵐ t, t ∈ Ioo a c → ∃ α' γ', HasDerivAt α α' t ∧ HasDerivAt γ γ' t ∧ α' ≤ l t * γ t ∧ γ' ≤ l t * α t)
    (h3 : α a ≤ 0) (h4 : γ a ≤ 0) : α c ≤ 0 ∧ γ c ≤ 0 := by
  have ac1 : ∀ (σ t : ℝ), AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (σ * L t)) a t := fun σ t ↦
    (by fun_prop : ContDiff ℝ 1 fun t ↦ Real.exp (σ * L t)).contDiffOn.absolutelyContinuousOnInterval
  have d1 : ∀ σ t, HasDerivAt (fun t ↦ Real.exp (σ * L t)) (Real.exp (σ * L t) * (σ * l t)) t := fun σ t ↦
    ((hd t).const_mul σ).exp
  have sub : ∀ t ∈ Icc a c, uIcc a t ⊆ uIcc a c := fun t ht ↦ by
    rw [uIcc_of_le ht.1, uIcc_of_le hac]; exact Icc_subset_Icc_right ht.2
  have hsum : ∀ t ∈ Icc a c, α t + γ t ≤ 0 := by
    intro t ht
    have key := ac_le_of_deriv_nonneg ht.1
      (((h1.mono (sub t ht)).add (h2.mono (sub t ht))).fun_mul (ac1 (-1) t)).fun_neg (by
        filter_upwards [h] with v h5 hv
        obtain ⟨α', γ', h6, h7, h8, h9⟩ := h5 ⟨hv.1, hv.2.trans_le ht.2⟩
        refine ⟨_, ((h6.fun_add h7).fun_mul (d1 (-1) v)).fun_neg, ?_⟩
        have := Real.exp_pos (-1 * L v)
        nlinarith)
    simp only [Pi.add_apply, neg_le_neg_iff] at key
    have e1 := Real.exp_pos (-1 * L t)
    have e2 := Real.exp_pos (-1 * L a)
    by_contra hlt
    nlinarith [mul_pos (not_le.1 hlt) e1, mul_nonneg (by linarith : 0 ≤ -(α a + γ a)) e2.le]
  have one : ∀ f f₂ : ℝ → ℝ, AbsolutelyContinuousOnInterval f a c → f a ≤ 0 → (∀ t, f t + f₂ t = α t + γ t) →
      (∀ᵐ t, t ∈ Ioo a c → ∃ f', HasDerivAt f f' t ∧ f' ≤ l t * f₂ t) → f c ≤ 0 := by
    intro f f₂ hf hfa hff hdf
    have key := ac_le_of_deriv_nonneg hac (hf.fun_mul (ac1 1 c)).fun_neg (by
      filter_upwards [hdf] with v h5 hv
      obtain ⟨f', h6, h7⟩ := h5 hv
      refine ⟨_, (h6.fun_mul (d1 1 v)).fun_neg, ?_⟩
      have e1 := Real.exp_pos (1 * L v)
      have hv' : v ∈ Icc a c := ⟨hv.1.le, hv.2.le⟩
      have e2 := mul_nonpos_of_nonneg_of_nonpos (hl v hv') ((hff v).trans_le (hsum v hv'))
      nlinarith [mul_nonneg (by nlinarith : 0 ≤ -(f' + l v * f v)) e1.le])
    simp only [neg_le_neg_iff] at key
    have e1 := Real.exp_pos (1 * L c)
    have e2 := Real.exp_pos (1 * L a)
    by_contra hlt
    nlinarith [mul_pos (not_le.1 hlt) e1, mul_nonneg (by linarith : 0 ≤ -f a) e2.le]
  exact ⟨one α γ h1 h3 (fun _ ↦ rfl) (h.mono fun t h5 h6 ↦ by
      obtain ⟨α', γ', h7, h8, h9, h10⟩ := h5 h6; exact ⟨α', h7, h9⟩),
    one γ α h2 h4 (fun _ ↦ add_comm _ _) (h.mono fun t h5 h6 ↦ by
      obtain ⟨α', γ', h7, h8, h9, h10⟩ := h5 h6; exact ⟨γ', h8, h10⟩)⟩

/-- The first time at which a continuous function reaches a level. -/
theorem first_time {g : ℝ → ℝ} {a c V : ℝ} (hg : Continuous g) (ha : g a < c) (haV : a ≤ V) (hV : c ≤ g V) :
    ∃ t ∈ Icc a V, g t = c ∧ ∀ v ∈ Icc a t, g v ≤ c := by
  have hc : IsCompact (Icc a V ∩ g ⁻¹' Ici c) := isCompact_Icc.inter_right (isClosed_Ici.preimage hg)
  obtain ⟨t, ht, hmin⟩ := hc.exists_isLeast ⟨V, ⟨haV, le_rfl⟩, hV⟩
  have hlt : ∀ v ∈ Icc a t, v ≠ t → g v < c := fun v hv hne ↦ by
    by_contra hno
    exact hne (le_antisymm hv.2 (hmin ⟨⟨hv.1, hv.2.trans ht.1.2⟩, not_lt.1 hno⟩))
  have heq : g t = c := by
    obtain ⟨v, hv, hvc⟩ := intermediate_value_Icc ht.1.1 hg.continuousOn ⟨ha.le, ht.2⟩
    by_contra hne
    have : v ≠ t := fun e ↦ hne (e ▸ hvc)
    exact absurd hvc (hlt v hv this).ne
  exact ⟨t, ht.1, heq, fun v hv ↦ by
    by_cases e : v = t
    · rw [e, heq]
    · exact (hlt v hv e).le⟩

/-- Continuity argument with the inequalities available up to the current time. -/
theorem stay_pos' {κ : Type*} [Finite κ] {f : κ → ℝ → ℝ} {a T : ℝ} (hf : ∀ i, Continuous (f i))
    (h0 : ∀ i, 0 < f i a) (h : ∀ τ ∈ Icc a T, (∀ t ∈ Icc a τ, ∀ i, 0 ≤ f i t) → ∀ i, 0 < f i τ) :
    ∀ t ∈ Icc a T, ∀ i, 0 < f i t := by
  by_contra hno
  push Not at hno
  obtain ⟨t, ht, i, hi⟩ := hno
  have hS : IsCompact (⋃ i, Icc a T ∩ f i ⁻¹' Iic 0) := isCompact_iUnion fun i ↦
    isCompact_Icc.inter_right (isClosed_Iic.preimage (hf i))
  obtain ⟨τ, hτ, hmin⟩ := hS.exists_isLeast ⟨t, mem_iUnion.2 ⟨i, ht, hi⟩⟩
  obtain ⟨k, hk, hk2⟩ := mem_iUnion.1 hτ
  have hb : ∀ v ∈ Ico a τ, ∀ l, 0 < f l v := fun v hv l ↦ by
    by_contra hlt
    exact absurd (hmin (mem_iUnion.2 ⟨l, ⟨hv.1, hv.2.le.trans hk.2⟩, not_lt.1 hlt⟩)) (not_le.2 hv.2)
  have haτ : a ≠ τ := fun e ↦ absurd (h0 k) (not_lt.2 (e ▸ hk2))
  refine absurd (h τ hk (fun v hv l ↦ ?_) k) (not_lt.2 hk2)
  have hcl : closure (Ico a τ) ⊆ f l ⁻¹' Ici 0 :=
    closure_minimal (fun v hv ↦ (hb v hv l).le) (isClosed_Ici.preimage (hf l))
  rw [closure_Ico haτ] at hcl
  exact hcl hv

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The growth rate of a neuron active on `S`. -/
noncomputable def rate (N : ℝ) (z : ι → ℝ) (S : Finset ι) : ℝ := √(∑ i ∈ S, z i ^ 2) / N

namespace ClassFlow
variable {N P : ℝ} {I : Finset ι} {A : κ → Finset ι} {z : ι → ℝ} {b : κ → ℝ → ℝ}
  {u : κ → ι → ℝ → ℝ} {e : ι → ℝ → ℝ} {t₀ : ℝ} (h : ClassFlow N P I A z b u e t₀)
include h

theorem rate_pos {j : κ} {i : ι} (hi : i ∈ A j) : 0 < rate N z (A j) := by
  have := h.N_pos
  have h1 : 0 < ∑ i ∈ A j, z i ^ 2 :=
    Finset.sum_pos (fun k hk ↦ pow_pos (h.z_pos k (h.sub j hk)) 2) ⟨i, hi⟩
  unfold rate; positivity

theorem sum_sq_eq (j : κ) : ∑ i ∈ A j, z i ^ 2 = N ^ 2 * rate N z (A j) ^ 2 := by
  have := h.N_pos
  rw [rate, div_pow, Real.sq_sqrt (by positivity)]; field_simp

/-- Two-sided comparison with explicit solutions, while `z m ≤ e ≤ z g`. -/
theorem compare {η : ℝ} (hη : 0 ≤ η) (hup : ∀ j, ∀ i ∈ A j, 0 < u j i t₀)
    (hu0 : ∀ j, ∀ i ∈ A j, u j i t₀ ≤ η * b j t₀ * z i / (N * rate N z (A j)))
    {g m : ℝ → ℝ} (hm : Continuous m) (hg : Continuous g) {t : ℝ} (ht : t₀ ≤ t)
    (hm0 : ∀ v ∈ Icc t₀ t, 0 ≤ m v) (hge : ∀ v ∈ Icc t₀ t, ∀ i ∈ I, z i * m v ≤ e i v ∧ e i v ≤ z i * g v)
    (j : κ) (i : ι) (hi : i ∈ A j) :
    b j t₀ * Real.cosh (rate N z (A j) * ∫ v in t₀..t, m v) ≤ b j t ∧
    b j t ≤ b j t₀ * (Real.cosh (rate N z (A j) * ∫ v in t₀..t, g v) +
      η * Real.sinh (rate N z (A j) * ∫ v in t₀..t, g v)) ∧
    z i * b j t₀ * Real.sinh (rate N z (A j) * ∫ v in t₀..t, m v) / (N * rate N z (A j)) ≤ u j i t ∧
    u j i t ≤ z i * b j t₀ * (Real.sinh (rate N z (A j) * ∫ v in t₀..t, g v) +
      η * Real.cosh (rate N z (A j) * ∫ v in t₀..t, g v)) / (N * rate N z (A j)) := by
  have hN := h.N_pos
  have hj : (A j).Nonempty := ⟨i, hi⟩
  set ω := rate N z (A j) with hω'
  have hω : 0 < ω := h.rate_pos hi
  have hb0 := h.b_pos t₀ le_rfl j hj
  have hsq : ∑ i ∈ A j, z i ^ 2 = N ^ 2 * ω ^ 2 := h.sum_sq_eq j
  have hzp : ∀ k ∈ A j, 0 < z k := fun k hk ↦ h.z_pos k (h.sub j hk)
  have he0 : ∀ v ∈ Icc t₀ t, ∀ k ∈ A j, 0 ≤ e k v := fun v hv k hk ↦
    (mul_nonneg (hzp k hk).le (hm0 v hv)).trans (hge v hv k (h.sub j hk)).1
  have hg0 : ∀ v ∈ Icc t₀ t, 0 ≤ g v := fun v hv ↦ by
    have h1 := (he0 v hv i hi).trans (hge v hv i (h.sub j hi)).2
    exact nonneg_of_mul_nonneg_right h1 (hzp i hi)
  -- activations do not decrease
  have hupos : ∀ v ∈ Icc t₀ t, ∀ k ∈ A j, 0 < u j k v := by
    intro v hv k hk
    refine (hup j k hk).trans_le (ac_le_of_deriv_nonneg hv.1 (ac_sub (h.ac_u j k) h.start hv.1) ?_)
    filter_upwards [h.ode_u] with τ h1 hτ
    refine ⟨_, h1 hτ.1 j k hk, ?_⟩
    have h2 := he0 τ ⟨hτ.1.le, hτ.2.le.trans hv.2⟩ k hk
    have h3 := h.b_pos τ hτ.1.le j hj
    have h4 : (0 : ℝ) ≤ if 0 < u j k τ then 1 else 0 := by split_ifs <;> norm_num
    positivity
  set q : ℝ → ℝ := fun v ↦ (1 / (N * ω)) * ∑ k ∈ A j, z k * u j k v
  have acq : AbsolutelyContinuousOnInterval q t₀ t :=
    (ac_sum _ fun k _ ↦ (ac_sub (h.ac_u j k) h.start ht).const_mul _).const_mul _
  have acb := ac_sub (h.ac_b j) h.start ht
  have dq : ∀ᵐ v, v ∈ Ioo t₀ t → HasDerivAt (b j) ((1 / N) * ∑ k ∈ A j, e k v * u j k v) v ∧
      HasDerivAt q ((1 / (N * ω)) * ∑ k ∈ A j, z k * (b j v / N * e k v)) v ∧
      ∀ k ∈ A j, HasDerivAt (u j k) (b j v / N * e k v) v := by
    filter_upwards [h.ode_b, h.ode_u] with v h1 h2 hv
    have h3 : ∀ k ∈ A j, HasDerivAt (u j k) (b j v / N * e k v) v := fun k hk ↦ by
      have := h2 hv.1 j k hk
      rwa [ite_eq_left (hupos v ⟨hv.1.le, hv.2.le⟩ k hk), mul_one] at this
    exact ⟨h1 hv.1 j hj, (HasDerivAt.fun_sum fun k hk ↦ (h3 k hk).const_mul (z k)).const_mul _, h3⟩
  have hq0 : 0 ≤ q t₀ ∧ q t₀ ≤ η * b j t₀ := by
    constructor
    · have : 0 ≤ ∑ k ∈ A j, z k * u j k t₀ := Finset.sum_nonneg fun k hk ↦
        mul_nonneg (hzp k hk).le (hup j k hk).le
      simp only [q]; positivity
    · calc q t₀ ≤ (1 / (N * ω)) * ∑ k ∈ A j, (η * b j t₀ / (N * ω)) * z k ^ 2 := by
            simp only [q]
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
            calc _ ≤ z k * (η * b j t₀ * z k / (N * ω)) :=
                  mul_le_mul_of_nonneg_left (hu0 j k hk) (hzp k hk).le
              _ = _ := by ring
        _ = _ := by rw [← Finset.mul_sum, hsq]; field_simp
  set G : ℝ → ℝ := fun v ↦ ∫ v in t₀..v, g v
  set M : ℝ → ℝ := fun v ↦ ∫ v in t₀..v, m v
  have hG := clock_contDiff hg t₀
  have hM := clock_contDiff hm t₀
  have dG : ∀ v, HasDerivAt (fun v ↦ ω * G v) (ω * g v) v := fun v ↦ (clock_hasDerivAt hg t₀ v).const_mul ω
  have dM : ∀ v, HasDerivAt (fun v ↦ ω * M v) (ω * m v) v := fun v ↦ (clock_hasDerivAt hm t₀ v).const_mul ω
  have hG0 : G t₀ = 0 := by simp [G]
  have hM0 : M t₀ = 0 := by simp [M]
  -- upper bounds
  have upper := fun v (hv : v ∈ Icc t₀ t) ↦ coop (a := t₀) (c := v) (α := fun v ↦ b j v - b j t₀ *
      (Real.cosh (ω * G v) + η * Real.sinh (ω * G v)))
    (γ := fun v ↦ q v - b j t₀ * (Real.sinh (ω * G v) + η * Real.cosh (ω * G v))) (L := fun v ↦ ω * G v)
    (l := fun v ↦ ω * g v) hv.1
    ((ac_sub (h.ac_b j) h.start hv.1).sub (by fun_prop : ContDiff ℝ 1 fun v ↦ b j t₀ *
      (Real.cosh (ω * G v) + η * Real.sinh (ω * G v))).contDiffOn.absolutelyContinuousOnInterval)
    ((acq.mono (by rw [uIcc_of_le hv.1, uIcc_of_le ht]; exact Icc_subset_Icc_right hv.2)).sub
      (by fun_prop : ContDiff ℝ 1 fun v ↦ b j t₀ *
      (Real.sinh (ω * G v) + η * Real.cosh (ω * G v))).contDiffOn.absolutelyContinuousOnInterval)
    (by fun_prop) dG (fun τ hτ ↦ mul_nonneg hω.le (hg0 τ ⟨hτ.1, hτ.2.trans hv.2⟩)) (by
      filter_upwards [dq] with τ h1 hτ
      have hτ' : τ ∈ Icc t₀ t := ⟨hτ.1.le, hτ.2.le.trans hv.2⟩
      obtain ⟨h2, h3, -⟩ := h1 ⟨hτ.1, hτ.2.trans_le hv.2⟩
      refine ⟨_, _, h2.fun_sub (((dG τ).cosh.fun_add ((dG τ).sinh.const_mul η)).const_mul _),
        h3.fun_sub (((dG τ).sinh.fun_add ((dG τ).cosh.const_mul η)).const_mul _), ?_, ?_⟩
      · have : (1 / N) * ∑ k ∈ A j, e k τ * u j k τ ≤ ω * g τ * q τ := by
          calc _ ≤ (1 / N) * ∑ k ∈ A j, g τ * (z k * u j k τ) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
                calc _ ≤ z k * g τ * u j k τ :=
                      mul_le_mul_of_nonneg_right (hge τ hτ' k (h.sub j hk)).2 (hupos τ hτ' k hk).le
                  _ = _ := by ring
            _ = _ := by rw [← Finset.mul_sum]; simp only [q]; field_simp
        linarith
      · have : (1 / (N * ω)) * ∑ k ∈ A j, z k * (b j τ / N * e k τ) ≤ ω * g τ * b j τ := by
          have hbτ := h.b_pos τ hτ.1.le j hj
          calc _ ≤ (1 / (N * ω)) * ∑ k ∈ A j, (b j τ / N * g τ) * z k ^ 2 := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
                calc _ ≤ z k * (b j τ / N * (z k * g τ)) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hge τ hτ' k (h.sub j hk)).2
                        (by positivity)) (hzp k hk).le
                  _ = _ := by ring
            _ = _ := by rw [← Finset.mul_sum, hsq]; field_simp
        linarith) (by simp [hG0]) (by simp [hG0]; linarith [hq0.2])
  have lower := fun v (hv : v ∈ Icc t₀ t) ↦ coop (a := t₀) (c := v)
    (α := fun v ↦ b j t₀ * Real.cosh (ω * M v) - b j v)
    (γ := fun v ↦ b j t₀ * Real.sinh (ω * M v) - q v) (L := fun v ↦ ω * M v) (l := fun v ↦ ω * m v) hv.1
    ((by fun_prop : ContDiff ℝ 1 fun v ↦ b j t₀ *
      Real.cosh (ω * M v)).contDiffOn.absolutelyContinuousOnInterval.sub (ac_sub (h.ac_b j) h.start hv.1))
    ((by fun_prop : ContDiff ℝ 1 fun v ↦ b j t₀ *
      Real.sinh (ω * M v)).contDiffOn.absolutelyContinuousOnInterval.sub
      (acq.mono (by rw [uIcc_of_le hv.1, uIcc_of_le ht]; exact Icc_subset_Icc_right hv.2)))
    (by fun_prop) dM (fun τ hτ ↦ mul_nonneg hω.le (hm0 τ ⟨hτ.1, hτ.2.trans hv.2⟩)) (by
      filter_upwards [dq] with τ h1 hτ
      have hτ' : τ ∈ Icc t₀ t := ⟨hτ.1.le, hτ.2.le.trans hv.2⟩
      obtain ⟨h2, h3, -⟩ := h1 ⟨hτ.1, hτ.2.trans_le hv.2⟩
      refine ⟨_, _, ((dM τ).cosh.const_mul _).fun_sub h2, ((dM τ).sinh.const_mul _).fun_sub h3, ?_, ?_⟩
      · have : ω * m τ * q τ ≤ (1 / N) * ∑ k ∈ A j, e k τ * u j k τ := by
          calc _ = (1 / N) * ∑ k ∈ A j, m τ * (z k * u j k τ) := by
                rw [← Finset.mul_sum]; simp only [q]; field_simp
            _ ≤ _ := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
                calc _ = z k * m τ * u j k τ := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_right (hge τ hτ' k (h.sub j hk)).1 (hupos τ hτ' k hk).le
        linarith
      · have : ω * m τ * b j τ ≤ (1 / (N * ω)) * ∑ k ∈ A j, z k * (b j τ / N * e k τ) := by
          have hbτ := h.b_pos τ hτ.1.le j hj
          calc _ = (1 / (N * ω)) * ∑ k ∈ A j, (b j τ / N * m τ) * z k ^ 2 := by
                rw [← Finset.mul_sum, hsq]; field_simp
            _ ≤ _ := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
                calc _ = z k * (b j τ / N * (z k * m τ)) := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hge τ hτ' k (h.sub j hk)).1
                        (by positivity)) (hzp k hk).le
        linarith) (by simp [hM0]) (by simp [hM0]; exact hq0.1)
  have htt : t ∈ Icc t₀ t := ⟨ht, le_rfl⟩
  have hzi := hzp i hi
  refine ⟨by linarith [(lower t htt).1], by linarith [(upper t htt).1], ?_, ?_⟩
  · have key := ac_le_of_deriv_nonneg (f := fun v ↦ u j i v - z i * b j t₀ / (N * ω) * Real.sinh (ω * M v)) ht
      ((ac_sub (h.ac_u j i) h.start ht).sub (by fun_prop : ContDiff ℝ 1 fun v ↦ z i * b j t₀ / (N * ω) *
        Real.sinh (ω * M v)).contDiffOn.absolutelyContinuousOnInterval) (by
      filter_upwards [dq] with τ h1 hτ
      have hτ' : τ ∈ Icc t₀ t := ⟨hτ.1.le, hτ.2.le⟩
      refine ⟨_, ((h1 hτ).2.2 i hi).fun_sub ((dM τ).sinh.const_mul _), ?_⟩
      have h2 := (lower τ hτ').1
      have h3 := hm0 τ hτ'
      have hbτ := h.b_pos τ hτ.1.le j hj
      rw [sub_nonneg]
      calc _ = (b j t₀ * Real.cosh (ω * M τ)) / N * (z i * m τ) := by field_simp
        _ ≤ b j τ / N * e i τ := by
            gcongr
            · linarith
            · exact (hge τ hτ' i (h.sub j hi)).1)
    simp only [hM0, mul_zero, Real.sinh_zero, sub_zero] at key
    have h1 := (hup j i hi).le
    have h2 : z i * b j t₀ / (N * ω) * Real.sinh (ω * M t) = z i * b j t₀ * Real.sinh (ω * M t) / (N * ω) := by
      ring
    linarith
  · have key := ac_le_of_deriv_nonneg (f := fun v ↦ z i * b j t₀ / (N * ω) *
        (Real.sinh (ω * G v) + η * Real.cosh (ω * G v)) - u j i v) ht
      ((by fun_prop : ContDiff ℝ 1 fun v ↦ z i * b j t₀ / (N * ω) *
        (Real.sinh (ω * G v) + η * Real.cosh (ω * G v))).contDiffOn.absolutelyContinuousOnInterval.sub
        (ac_sub (h.ac_u j i) h.start ht)) (by
      filter_upwards [dq] with τ h1 hτ
      have hτ' : τ ∈ Icc t₀ t := ⟨hτ.1.le, hτ.2.le⟩
      refine ⟨_, (((dG τ).sinh.fun_add ((dG τ).cosh.const_mul η)).const_mul _).fun_sub ((h1 hτ).2.2 i hi), ?_⟩
      have h2 := (upper τ hτ').1
      have h3 := hg0 τ hτ'
      have hbτ := h.b_pos τ hτ.1.le j hj
      rw [sub_nonneg]
      calc b j τ / N * e i τ ≤ (b j t₀ * (Real.cosh (ω * G τ) + η * Real.sinh (ω * G τ))) / N * (z i * g τ) := by
            exact mul_le_mul (div_le_div_of_nonneg_right (by linarith) hN.le) (hge τ hτ' i (h.sub j hi)).2
              (he0 τ hτ' i hi) (div_nonneg (hbτ.le.trans (by linarith)) hN.le)
        _ = _ := by field_simp)
    simp only [hG0, mul_zero, Real.sinh_zero, Real.cosh_zero, zero_add, mul_one] at key
    have h1 := hu0 j i hi
    have h2 : η * b j t₀ * z i / (N * ω) = z i * b j t₀ / (N * ω) * η := by ring
    have h3 : z i * b j t₀ / (N * ω) * (Real.sinh (ω * G t) + η * Real.cosh (ω * G t)) =
      z i * b j t₀ * (Real.sinh (ω * G t) + η * Real.cosh (ω * G t)) / (N * ω) := by ring
    linarith

end ClassFlow
end ShallowRelu

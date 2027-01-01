import Hciz.Ends
import Hciz.Path

/-!
# Proposition 3.4: discretizing a trajectory

An admissible trajectory of finite energy is turned into particles by averaging over the mass variable. The
discrete energy of the particles is at most the energy of the trajectory, up to errors that vanish.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Hciz

/-- Lebesgue measure on `(0, 1) × ℝ`. -/
noncomputable abbrev strip : Measure (ℝ × ℝ) := (volume.restrict (Ioo (0 : ℝ) 1)).prod volume

theorem ae_strip_mem : ∀ᵐ p ∂strip, p.1 ∈ Ioo (0 : ℝ) 1 :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_I)

theorem integral_unit (f : ℝ → ℝ) : ∫ t in (0 : ℝ)..1, f t = ∫ t in Ioo (0 : ℝ) 1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- The velocity of the averaged particle `i`. -/
noncomputable def vel (ρ v : ℝ → ℝ → ℝ) (n i : ℕ) (t : ℝ) : ℝ :=
  ∫ x, psi n i ((law ρ t).real (Iic x)) * (v t x * ρ t x)

/-- The pressure between the averaged particles `i` and `i + 1`. -/
noncomputable def pres (ρ : ℝ → ℝ → ℝ) (n i : ℕ) (t : ℝ) : ℝ :=
  ∫ x, (Psi n i ((law ρ t).real (Iic x)) - Psi n (i + 1) ((law ρ t).real (Iic x))) * ρ t x ^ 3

namespace IsAdmissible

variable {μ ν : Measure ℝ} {ρ v : ℝ → ℝ → ℝ} {R : ℝ} {r₀ r₁ : ℝ → ℝ} {N : ℕ}

/-- The two parts of a finite energy. -/
theorem energy_parts (h : IsAdmissible μ ν ρ v) (hE : energy ρ v ≠ ∞) :
    Integrable (fun p : ℝ × ℝ ↦ v p.1 p.2 ^ 2 * ρ p.1 p.2) strip ∧
    Integrable (fun p : ℝ × ℝ ↦ ρ p.1 p.2 ^ 3) strip ∧
    energy ρ v = ENNReal.ofReal (1 / 2 * ((∫ p, v p.1 p.2 ^ 2 * ρ p.1 p.2 ∂strip) +
      Real.pi ^ 2 / 3 * ∫ p, ρ p.1 p.2 ^ 3 ∂strip)) := by
  have mρ : Measurable fun p : ℝ × ℝ ↦ ρ p.1 p.2 := h.measurable_density
  have mv : Measurable fun p : ℝ × ℝ ↦ v p.1 p.2 := h.measurable_velocity
  set f : ℝ × ℝ → ℝ := fun p ↦ (v p.1 p.2 ^ 2 + Real.pi ^ 2 / 3 * ρ p.1 p.2 ^ 2) * ρ p.1 p.2
  have mf : Measurable f := ((mv.pow_const 2).add ((mρ.pow_const 2).const_mul _)).mul mρ
  have hρ : ∀ᵐ p ∂strip, 0 ≤ ρ p.1 p.2 := ae_strip_mem.mono fun p hp ↦ h.nonneg _ hp _
  have hf0 : 0 ≤ᵐ[strip] f := hρ.mono fun p hp ↦ by simp only [Pi.zero_apply, f]; positivity
  have e : energy ρ v = 2⁻¹ * ∫⁻ p, ENNReal.ofReal (f p) ∂strip := by
    rw [lintegral_prod _ mf.ennreal_ofReal.aemeasurable]; rfl
  have hfin : ∫⁻ p, ENNReal.ofReal (f p) ∂strip < ∞ := by
    rw [lt_top_iff_ne_top]; intro c
    rw [e, c] at hE; simp at hE
  have hf : Integrable f strip := ⟨mf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hf0).2 hfin⟩
  have h1 : Integrable (fun p : ℝ × ℝ ↦ v p.1 p.2 ^ 2 * ρ p.1 p.2) strip := by
    refine hf.mono' ((mv.pow_const 2).mul mρ).aestronglyMeasurable (hρ.mono fun p hp ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp
  have h2 : Integrable (fun p : ℝ × ℝ ↦ ρ p.1 p.2 ^ 3) strip := by
    refine ((hf.sub h1).const_mul (Real.pi ^ 2 / 3)⁻¹).congr (ae_of_all _ fun p ↦ ?_)
    simp only [Pi.sub_apply, f]
    have := Real.pi_pos
    field_simp; ring
  refine ⟨h1, h2, ?_⟩
  rw [e, ← ofReal_integral_eq_lintegral_ofReal hf hf0, ← integral_const_mul, ← integral_add h1 (h2.const_mul _),
    ENNReal.ofReal_mul (by norm_num)]
  congr 1
  · rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
  · congr 1
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp only [f]; ring

theorem isProb_law (h : IsAdmissible μ ν ρ v) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (law ρ t) := law_isProbabilityMeasure (h.mass t ht)

/-- A bounded function of the distribution function, times an integrable function. -/
theorem integrable_weight (h : IsAdmissible μ ν ρ v) {K : ℝ → ℝ} (hK : Continuous K) {C : ℝ}
    (hC : ∀ ω, |K ω| ≤ C) {f : ℝ × ℝ → ℝ} (hf : Integrable f strip) :
    Integrable (fun p : ℝ × ℝ ↦ K ((law ρ p.1).real (Iic p.2)) * f p) strip :=
  hf.bdd_mul (c := C) (hK.measurable.comp (measurable_cdf_law h.measurable_density)).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ hC _)

theorem abs_psi_le (n i : ℕ) (ω : ℝ) : |psi n i ω| ≤ n := by
  rw [abs_of_nonneg (psi_nonneg _ _ _)]; exact psi_le _ _ _

theorem integrableOn_vel (h : IsAdmissible μ ν ρ v) (n i : ℕ) : IntegrableOn (vel ρ v n i) (Ioo 0 1) :=
  (h.integrable_weight (continuous_psi n i) (abs_psi_le n i) h.integrable_momentum).integral_prod_left

/-- Jensen's inequality for the velocities. -/
theorem vel_sq_le (h : IsAdmissible μ ν ρ v)
    (h2 : Integrable (fun p : ℝ × ℝ ↦ v p.1 p.2 ^ 2 * ρ p.1 p.2) strip) {i : ℕ} (hi : i ∈ Finset.Icc 1 N) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), vel ρ v (N + 1) i t ^ 2 ≤
      ∫ x, psi (N + 1) i ((law ρ t).real (Iic x)) * (v t x ^ 2 * ρ t x) := by
  rw [Finset.mem_Icc] at hi
  have a1 := (h.integrable_weight (continuous_psi (N + 1) i) (abs_psi_le (N + 1) i)
    h.integrable_momentum).prod_right_ae
  have a2 := (h.integrable_weight (continuous_psi (N + 1) i) (abs_psi_le (N + 1) i) h2).prod_right_ae
  filter_upwards [a1, a2, ae_restrict_mem measurableSet_I] with t b1 b2 ht
  have := h.isProb_law ht
  have h0 := h.nonneg t ht
  have hac : law ρ t ≪ volume := withDensity_absolutelyContinuous _ _
  have hone : ∫ x, psi (N + 1) i ((law ρ t).real (Iic x)) * ρ t x = 1 := by
    rw [← integral_law h.measurable_density h0 fun x ↦ psi (N + 1) i ((law ρ t).real (Iic x)),
      integral_comp_cdf hac (continuous_psi _ _), integral_psi hi.1 (by omega)]
  have hint : Integrable fun x ↦ psi (N + 1) i ((law ρ t).real (Iic x)) * ρ t x := by
    by_contra c; rw [integral_undef c] at hone; exact zero_ne_one hone
  have := sq_integral_mul_le (m := volume) (f := v t)
    (ae_of_all _ fun x ↦ mul_nonneg (psi_nonneg (N + 1) i _) (h0 x)) hint hone
    (b1.congr (ae_of_all _ fun x ↦ by ring)) (b2.congr (ae_of_all _ fun x ↦ by ring))
  refine (le_of_eq ?_).trans (this.trans (le_of_eq ?_))
  · rw [vel]; congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  · exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

/-- The kinetic energy of the particles. -/
theorem sum_vel_sq_le (h : IsAdmissible μ ν ρ v)
    (h2 : Integrable (fun p : ℝ × ℝ ↦ v p.1 p.2 ^ 2 * ρ p.1 p.2) strip) :
    (∀ i ∈ Finset.Icc 1 N, IntegrableOn (fun t ↦ vel ρ v (N + 1) i t ^ 2) (Ioo 0 1)) ∧
    ∑ i ∈ Finset.Icc 1 N, ∫ t in (0 : ℝ)..1, vel ρ v (N + 1) i t ^ 2 ≤
      (N + 1) * ∫ p, v p.1 p.2 ^ 2 * ρ p.1 p.2 ∂strip := by
  have hW := fun i ↦ h.integrable_weight (continuous_psi (N + 1) i) (abs_psi_le (N + 1) i) h2
  have hI : ∀ i ∈ Finset.Icc 1 N, IntegrableOn (fun t ↦ vel ρ v (N + 1) i t ^ 2) (Ioo 0 1) := fun i hi ↦
    (hW i).integral_prod_left.mono' ((h.integrableOn_vel (N + 1) i).aestronglyMeasurable.pow 2)
      ((h.vel_sq_le h2 hi).mono fun t ht ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨hI, ?_⟩
  calc ∑ i ∈ Finset.Icc 1 N, ∫ t in (0 : ℝ)..1, vel ρ v (N + 1) i t ^ 2
      ≤ ∑ i ∈ Finset.Icc 1 N, ∫ p, psi (N + 1) i ((law ρ p.1).real (Iic p.2)) *
          (v p.1 p.2 ^ 2 * ρ p.1 p.2) ∂strip := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [integral_unit, integral_prod _ (hW i)]
        exact integral_mono_ae (hI i hi) (hW i).integral_prod_left (h.vel_sq_le h2 hi)
    _ ≤ _ := by
        rw [← integral_finsetSum _ fun i _ ↦ hW i, ← integral_const_mul]
        refine integral_mono_ae (integrable_finsetSum _ fun i _ ↦ hW i) (h2.const_mul _) ?_
        filter_upwards [ae_strip_mem] with p hp
        rw [← Finset.sum_mul]
        have := sum_psi_le (N + 1) N ((law ρ p.1).real (Iic p.2))
        push_cast at this
        exact mul_le_mul_of_nonneg_right this (mul_nonneg (sq_nonneg _) (h.nonneg _ hp _))

/-- The pressure of the particles. -/
theorem sum_pres_le (h : IsAdmissible μ ν ρ v) (h3 : Integrable (fun p : ℝ × ℝ ↦ ρ p.1 p.2 ^ 3) strip) :
    (∀ i ∈ Finset.Ico 1 N, IntegrableOn (pres ρ (N + 1) i) (Ioo 0 1)) ∧
    ∑ i ∈ Finset.Ico 1 N, ∫ t in (0 : ℝ)..1, pres ρ (N + 1) i t ≤ ∫ p, ρ p.1 p.2 ^ 3 ∂strip := by
  have hW : ∀ i ∈ Finset.Ico 1 N, Integrable (fun p : ℝ × ℝ ↦ (Psi (N + 1) i ((law ρ p.1).real (Iic p.2)) -
      Psi (N + 1) (i + 1) ((law ρ p.1).real (Iic p.2))) * ρ p.1 p.2 ^ 3) strip := fun i hi ↦ by
    rw [Finset.mem_Ico] at hi
    obtain ⟨g1, g2, g3, -, -⟩ := Bdy.gap_facts (n := N + 1) hi.1 (by omega)
    exact h.integrable_weight g1 (C := 1) (fun ω ↦ by rw [abs_of_nonneg (g2 ω)]; exact g3 ω) h3
  refine ⟨fun i hi ↦ (hW i hi).integral_prod_left, ?_⟩
  have e : ∀ i ∈ Finset.Ico 1 N, ∫ t in (0 : ℝ)..1, pres ρ (N + 1) i t =
      ∫ p, (Psi (N + 1) i ((law ρ p.1).real (Iic p.2)) -
        Psi (N + 1) (i + 1) ((law ρ p.1).real (Iic p.2))) * ρ p.1 p.2 ^ 3 ∂strip :=
    fun i hi ↦ (integral_unit _).trans (integral_prod _ (hW i hi)).symm
  rw [Finset.sum_congr rfl e, ← integral_finsetSum _ hW]
  refine integral_mono_ae (integrable_finsetSum _ hW) h3 ?_
  filter_upwards [ae_strip_mem] with p hp
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (pow_nonneg (h.nonneg _ hp _) 3) (sum_Psi_sub_le _ _ _)

/-- The averaged particles at time `1`. -/
theorem center_one (h : IsAdmissible μ ν ρ v) (h₀ : Bdy μ R r₀) (h₁ : Bdy ν R r₁) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 N) : center ν R (N + 1) i = center μ R (N + 1) i +
      ∫ t in (0 : ℝ)..1, vel ρ v (N + 1) i t := by
  have := h₀.prob
  have := h₁.prob
  have key := (h.integral_comp_cdf_sub h₀.absCont h₁.absCont (hasDerivAt_Psi (N + 1) i) (continuous_psi _ _)
    (abs_psi_le _ _)).2
  have hz : ∀ x, x ∉ Ico (-R) R → Psi (N + 1) i (ν.real (Iic x)) - Psi (N + 1) i (μ.real (Iic x)) = 0 := by
    intro x hx
    by_cases c : x < -R
    · rw [h₀.left x c, h₁.left x c, sub_self]
    · have c' := not_lt.1 fun h' ↦ hx ⟨not_lt.1 c, h'⟩
      rw [h₀.right x c', h₁.right x c', sub_self]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [h₀.pos]),
    intervalIntegral.integral_sub (h₁.intervalIntegrable_Psi _ _ _ _) (h₀.intervalIntegrable_Psi _ _ _ _)] at key
  unfold center vel
  linarith

/-- The cubic constraint along the flow. -/
theorem flow_cub (h : IsAdmissible μ ν ρ v) (h₀ : Bdy μ R r₀) (h₁ : Bdy ν R r₁)
    (h3 : Integrable (fun p : ℝ × ℝ ↦ ρ p.1 p.2 ^ 3) strip) {i : ℕ} (hi : i ∈ Finset.Ico 1 N) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      center μ R (N + 1) i + ∫ u in (0 : ℝ)..t, vel ρ v (N + 1) i u ≤
        center μ R (N + 1) (i + 1) + ∫ u in (0 : ℝ)..t, vel ρ v (N + 1) (i + 1) u ∧
      Cub (1 / (N + 1)) ((center μ R (N + 1) (i + 1) + ∫ u in (0 : ℝ)..t, vel ρ v (N + 1) (i + 1) u) -
        (center μ R (N + 1) i + ∫ u in (0 : ℝ)..t, vel ρ v (N + 1) i u)) (pres ρ (N + 1) i t) := by
  have := h₀.prob
  have := h₁.prob
  rw [Finset.mem_Ico] at hi
  obtain ⟨g1, g2, g3, g4, g5⟩ := Bdy.gap_facts (n := N + 1) hi.1 (by omega)
  obtain ⟨k1, k2⟩ := h₀.pos_gap (n := N + 1) hi.1 (by omega)
  have c1 := (h.integral_comp_cdf_sub h₀.absCont h₁.absCont (hasDerivAt_Psi (N + 1) i) (continuous_psi _ _)
    (abs_psi_le _ _)).1
  have c2 := (h.integral_comp_cdf_sub h₀.absCont h₁.absCont (hasDerivAt_Psi (N + 1) (i + 1)) (continuous_psi _ _)
    (abs_psi_le _ _)).1
  filter_upwards [c1, c2, h3.prod_right_ae, ae_restrict_mem measurableSet_I] with t ⟨i1, e1⟩ ⟨i2, e2⟩ h3t ht
  have := h.isProb_law ht
  have hint : Integrable fun x ↦ Psi (N + 1) i ((law ρ t).real (Iic x)) -
      Psi (N + 1) (i + 1) ((law ρ t).real (Iic x)) :=
    ((i1.sub i2).add k1).congr (ae_of_all _ fun x ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have hgap : (center μ R (N + 1) (i + 1) + ∫ u in (0 : ℝ)..t, vel ρ v (N + 1) (i + 1) u) -
      (center μ R (N + 1) i + ∫ u in (0 : ℝ)..t, vel ρ v (N + 1) i u) =
      ∫ x, (Psi (N + 1) i ((law ρ t).real (Iic x)) - Psi (N + 1) (i + 1) ((law ρ t).real (Iic x))) := by
    have a1 := integral_sub i1 i2
    have a2 := integral_add (i1.sub i2) k1
    simp only [Pi.sub_apply] at a2
    rw [a1, e1, e2, ← k2] at a2
    have a3 : ∫ x, (Psi (N + 1) i ((law ρ t).real (Iic x)) - Psi (N + 1) (i + 1) ((law ρ t).real (Iic x))) =
        ∫ x, (Psi (N + 1) i ((law ρ t).real (Iic x)) - Psi (N + 1) i (μ.real (Iic x)) -
          (Psi (N + 1) (i + 1) ((law ρ t).real (Iic x)) - Psi (N + 1) (i + 1) (μ.real (Iic x))) +
          (Psi (N + 1) i (μ.real (Iic x)) - Psi (N + 1) (i + 1) (μ.real (Iic x)))) :=
      integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    rw [a3, a2]; unfold vel; ring
  have hc := cub_cdf h.measurable_density (h.nonneg t ht) h3t g1 g2 g3 hint
  rw [integral_Psi_sub hi.1 (by omega), ← hgap] at hc
  exact ⟨sub_nonneg.1 (hgap ▸ integral_nonneg fun x ↦ g2 _), by simpa [pres] using hc⟩

/-- The discrete problem is bounded by the energy of a trajectory, with explicit errors. -/
theorem discreteJ_le (h : IsAdmissible μ ν ρ v) (h₀ : Bdy μ R r₀) (h₁ : Bdy ν R r₁)
    (h2 : Integrable (fun p : ℝ × ℝ ↦ v p.1 p.2 ^ 2 * ρ p.1 p.2) strip)
    (h3 : Integrable (fun p : ℝ × ℝ ↦ ρ p.1 p.2 ^ 3) strip) {a b : ℕ → ℝ} (ha : IsQuantileGrid μ N a)
    (hb : IsQuantileGrid ν N b) {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η) :
    discreteJ N ε a b ≤ ENNReal.ofReal (1 / (2 * N) *
      ((1 + 4 * η) * (16 * R ^ 2 / η + (N + 1) * ∫ p, v p.1 p.2 ^ 2 * ρ p.1 p.2 ∂strip) +
        Real.pi ^ 2 / 3 * (N + 1) * ((∫ p, ρ p.1 p.2 ^ 3 ∂strip) +
          6 * η * ((∫ x, r₀ x ^ 3) + ∫ x, r₁ x ^ 3)))) := by
  obtain ⟨v1, v2⟩ := h.sum_vel_sq_le (N := N) h2
  obtain ⟨p1, p2⟩ := h.sum_pres_le (N := N) h3
  refine (discreteJ_le_of_flow hε hη (fun i _ ↦ h.integrableOn_vel (N + 1) i) v1
    (fun i hi ↦ h.center_one h₀ h₁ hi) p1 (fun i hi ↦ h₀.grid_cub (i := i) ha hi) (fun i hi ↦ h₀.pos_cub hi)
    (fun i hi ↦ h₁.pos_cub hi) (fun i hi ↦ h₁.grid_cub (i := i) hb hi) (fun i hi ↦ h.flow_cub h₀ h₁ h3 hi)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))) (by positivity)
  · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
    have s0 := h₀.sum_sq_pos_sub_le ha
    have s1 : ∑ i ∈ Finset.Icc 1 N, (b i - center ν R (N + 1) i) ^ 2 ≤ 8 * R ^ 2 :=
      (Finset.sum_congr rfl fun i _ ↦ by ring).trans_le (h₁.sum_sq_pos_sub_le hb)
    have t0 := div_le_div_of_nonneg_right s0 hη.le
    have t1 := div_le_div_of_nonneg_right s1 hη.le
    have e : 16 * R ^ 2 / η = 8 * R ^ 2 / η + 8 * R ^ 2 / η := by ring
    linarith
  · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    have s0 := h₀.sum_grid_pres_le ha
    have s1 := h₁.sum_grid_pres_le hb
    have s2 := h₀.sum_end_pres_le (N := N)
    have s3 := h₁.sum_end_pres_le (N := N)
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add s0 s2) hη.le,
      mul_le_mul_of_nonneg_left (add_le_add s3 s1) hη.le]

end IsAdmissible

/-- **Proposition 3.4.** -/
theorem lowerBoundOnJ : LowerBoundOnJ := by
  intro μ₀ μ₁ hμ₀ hμ₁ q₀ q₁ hq₀ hq₁ ε hε
  refine le_iInf fun ρ ↦ le_iInf fun v ↦ le_iInf fun h ↦ ?_
  by_cases hE : energy ρ v = ∞
  · rw [hE]; exact le_top
  obtain ⟨R₀, r₀, H₀⟩ := hμ₀.exists_bdy
  obtain ⟨R₁, r₁, H₁⟩ := hμ₁.exists_bdy
  have h₀ := H₀ (max R₀ R₁) (le_max_left _ _)
  have h₁ := H₁ (max R₀ R₁) (le_max_right _ _)
  set R := max R₀ R₁
  obtain ⟨h2, h3, e⟩ := h.energy_parts hE
  rw [e]
  set K := ∫ p, v p.1 p.2 ^ 2 * ρ p.1 p.2 ∂strip
  set P := ∫ p, ρ p.1 p.2 ^ 3 ∂strip
  set A := (∫ x, r₀ x ^ 3) + ∫ x, r₁ x ^ 3
  have step1 : ∀ η > 0, limsup (fun N ↦ discreteJ N ε (q₀ N) (q₁ N)) atTop ≤
      ENNReal.ofReal (1 / 2 * ((1 + 4 * η) * K + Real.pi ^ 2 / 3 * (P + 6 * η * A))) := by
    intro η hη
    have hu : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have hlim : Tendsto (fun N : ℕ ↦ 1 / 2 * ((1 + 4 * η) * (16 * R ^ 2 / η * (1 / (N : ℝ)) + (1 + 1 / (N : ℝ)) * K) +
        Real.pi ^ 2 / 3 * (1 + 1 / (N : ℝ)) * (P + 6 * η * A))) atTop
        (𝓝 (1 / 2 * ((1 + 4 * η) * (16 * R ^ 2 / η * 0 + (1 + 0) * K) +
        Real.pi ^ 2 / 3 * (1 + 0) * (P + 6 * η * A)))) :=
      ((((hu.const_mul _).add ((hu.const_add 1).mul_const K)).const_mul _).add
        (((hu.const_add 1).const_mul _).mul_const _)).const_mul _
    have hlim' := (ENNReal.continuous_ofReal.tendsto _).comp hlim
    refine (limsup_le_limsup ?_).trans (hlim'.limsup_eq.trans_le (le_of_eq (congrArg ENNReal.ofReal (by ring))))
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine (h.discreteJ_le h₀ h₁ h2 h3 (hq₀ N) (hq₁ N) hε.le hη).trans (le_of_eq ?_)
    have : (N : ℝ) ≠ 0 := by positivity
    simp only [Function.comp]
    congr 1
    change 1 / (2 * (N : ℝ)) * ((1 + 4 * η) * (16 * R ^ 2 / η + (N + 1) * K) +
      Real.pi ^ 2 / 3 * (N + 1) * (P + 6 * η * A)) = _
    field_simp
  have hlim : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (1 / 2 * ((1 + 4 * η) * K + Real.pi ^ 2 / 3 * (P + 6 * η * A))))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (1 / 2 * ((1 + 4 * 0) * K + Real.pi ^ 2 / 3 * (P + 6 * 0 * A))))) :=
    ((ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun η : ℝ ↦
      1 / 2 * ((1 + 4 * η) * K + Real.pi ^ 2 / 3 * (P + 6 * η * A)))).tendsto 0).mono_left nhdsWithin_le_nhds
  refine (ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono step1)).trans (le_of_eq ?_)
  congr 1; ring

end Hciz

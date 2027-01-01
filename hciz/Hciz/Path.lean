import Hciz.Steklov

/-!
# Gluing the particle paths

The particles of a flow on `[0, 1]` start at `A i` and stop at `B i`, near the quantiles `a i` and `b i`.
Straight bridges of duration `η` connect them, and the bridges cost little.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Hciz

/-- `P` is a primitive of the locally integrable function `f`. -/
structure Prim (f P : ℝ → ℝ) : Prop where
  integrable : ∀ a b, IntervalIntegrable f volume a b
  sub_eq : ∀ s t, P t - P s = ∫ u in s..t, f u

section glue

variable {f g P Q : ℝ → ℝ} {c : ℝ}

theorem intervalIntegrable_glue (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hg : ∀ a b, IntervalIntegrable g volume a b) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ if t ≤ c then f t else g t) volume a b := by
  have h : ∀ t, IntervalIntegrable (fun t ↦ if t ≤ c then f t else g t) volume c t := by
    intro t
    rcases le_total t c with h | h
    · refine (hf c t).congr_ae ((ae_restrict_mem measurableSet_uIoc).mono fun u hu ↦ ?_)
      rw [uIoc_of_ge h] at hu; simp [hu.2]
    · refine (hg c t).congr_ae ((ae_restrict_mem measurableSet_uIoc).mono fun u hu ↦ ?_)
      rw [uIoc_of_le h] at hu; simp [not_le.2 hu.1]
  exact (h a).symm.trans (h b)

theorem integral_glue_left {t : ℝ} (h : t ≤ c) :
    ∫ u in t..c, (if u ≤ c then f u else g u) = ∫ u in t..c, f u :=
  intervalIntegral.integral_congr fun u hu ↦ by rw [uIcc_of_le h] at hu; simp [hu.2]

theorem integral_glue_right {t : ℝ} (h : c ≤ t) :
    ∫ u in c..t, (if u ≤ c then f u else g u) = ∫ u in c..t, g u :=
  intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ by
    rw [uIoc_of_le h] at hu; simp [not_le.2 hu.1])

theorem integral_glue (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hg : ∀ a b, IntervalIntegrable g volume a b) {a b : ℝ} (ha : a ≤ c) (hb : c ≤ b) :
    ∫ u in a..b, (if u ≤ c then f u else g u) = (∫ u in a..c, f u) + ∫ u in c..b, g u := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_glue hf hg a c)
    (intervalIntegrable_glue hf hg c b), integral_glue_left ha, integral_glue_right hb]

theorem Prim.glue (hf : Prim f P) (hg : Prim g Q) (h : P c = Q c) :
    Prim (fun t ↦ if t ≤ c then f t else g t) (fun t ↦ if t ≤ c then P t else Q t) := by
  have hi := intervalIntegrable_glue (c := c) hf.integrable hg.integrable
  have key : ∀ t, (if t ≤ c then P t else Q t) - P c = ∫ u in c..t, (if u ≤ c then f u else g u) := by
    intro t
    rcases le_or_gt t c with ht | ht
    · rw [intervalIntegral.integral_symm, integral_glue_left ht, ← hf.sub_eq, if_pos ht]; ring
    · rw [integral_glue_right ht.le, ← hg.sub_eq, if_neg (not_le.2 ht), h]
  refine ⟨hi, fun s t ↦ ?_⟩
  rw [← intervalIntegral.integral_interval_sub_left (hi c t) (hi c s), ← key, ← key]; ring

theorem Prim.const (a : ℝ) : Prim (fun _ ↦ 0) (fun _ ↦ a) :=
  ⟨fun _ _ ↦ intervalIntegrable_const, by simp⟩

theorem Prim.affine (a k d : ℝ) : Prim (fun _ ↦ k) (fun t ↦ a + (t - d) * k) :=
  ⟨fun _ _ ↦ intervalIntegrable_const, fun s t ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring⟩

end glue

theorem integrable_cut {w : ℝ → ℝ} (h : IntegrableOn w (Ioo 0 1)) (a b : ℝ) :
    IntervalIntegrable ((Ioo (0 : ℝ) 1).indicator w) volume a b :=
  (h.integrable_indicator measurableSet_I).intervalIntegrable

theorem integral_cut {w : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ u in (0 : ℝ)..t, (Ioo (0 : ℝ) 1).indicator w u = ∫ u in (0 : ℝ)..t, w u := by
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
    indicator_of_mem (⟨hu.1, hu.2.trans_le ht.2⟩ : u ∈ Ioo (0 : ℝ) 1) w

/-- The velocity of a glued path. -/
noncomputable def gluedVel (η a A B b : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ -η then 0 else if t ≤ 0 then (A - a) / η else if t ≤ 1 then (Ioo (0 : ℝ) 1).indicator w t else
    if t ≤ 1 + η then (b - B) / η else 0

/-- The glued path. -/
noncomputable def gluedPath (η a A B b : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ -η then a else if t ≤ 0 then a + (t - -η) * ((A - a) / η) else
    if t ≤ 1 then A + ∫ u in (0 : ℝ)..t, (Ioo (0 : ℝ) 1).indicator w u else
    if t ≤ 1 + η then B + (t - 1) * ((b - B) / η) else b

/-- The pressure along a glued path. -/
noncomputable def gluedPres (c d : ℝ) (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then c else if t ≤ 1 then (Ioo (0 : ℝ) 1).indicator r t else d

theorem prim_glued {η a A B b : ℝ} {w : ℝ → ℝ} (hη : 0 < η) (hw : IntegrableOn w (Ioo 0 1))
    (hB : B = A + ∫ u in (0 : ℝ)..1, w u) :
    Prim (gluedVel η a A B b w) (gluedPath η a A B b w) := by
  have h3 : Prim ((Ioo (0 : ℝ) 1).indicator w) (fun t ↦ A + ∫ u in (0 : ℝ)..t, (Ioo (0 : ℝ) 1).indicator w u) :=
    ⟨integrable_cut hw, fun s t ↦ by
      rw [← intervalIntegral.integral_interval_sub_left (integrable_cut hw 0 t) (integrable_cut hw 0 s)]
      ring⟩
  refine (Prim.const a).glue ((Prim.affine a _ (-η)).glue (h3.glue
    ((Prim.affine B _ 1).glue (Prim.const b) ?_) ?_) ?_) ?_
  · field_simp; ring
  · rw [if_pos (by linarith), integral_cut (by simp), hB]; ring
  · rw [if_pos zero_le_one, intervalIntegral.integral_same]; field_simp; ring
  · rw [if_pos (by linarith)]; ring

theorem integral_gluedVel_sq {η a A B b : ℝ} {w : ℝ → ℝ} (hη : 0 < η)
    (hw : IntegrableOn (fun t ↦ w t ^ 2) (Ioo 0 1)) :
    (∀ c d, IntervalIntegrable (fun t ↦ gluedVel η a A B b w t ^ 2) volume c d) ∧
    ∫ t in (-(3 * η))..(1 + 3 * η), gluedVel η a A B b w t ^ 2 =
      (A - a) ^ 2 / η + (∫ t in (0 : ℝ)..1, w t ^ 2) + (b - B) ^ 2 / η := by
  have e : (fun t ↦ gluedVel η a A B b w t ^ 2) = fun t ↦ if t ≤ -η then (0 : ℝ) else
      if t ≤ 0 then ((A - a) / η) ^ 2 else if t ≤ 1 then (Ioo (0 : ℝ) 1).indicator (fun t ↦ w t ^ 2) t else
      if t ≤ 1 + η then ((b - B) / η) ^ 2 else 0 := by
    funext t
    simp only [gluedVel, ite_pow, indicator]
    norm_num
  have i0 : ∀ k : ℝ, ∀ c d, IntervalIntegrable (fun _ : ℝ ↦ k) volume c d :=
    fun k c d ↦ intervalIntegrable_const
  have i4 := intervalIntegrable_glue (c := 1 + η) (i0 (((b - B) / η) ^ 2)) (i0 0)
  have i3 := intervalIntegrable_glue (c := 1) (integrable_cut hw) i4
  have i2 := intervalIntegrable_glue (c := 0) (i0 (((A - a) / η) ^ 2)) i3
  rw [e]
  refine ⟨intervalIntegrable_glue (i0 0) i2, ?_⟩
  rw [integral_glue (i0 0) i2 (by linarith) (by linarith), integral_glue (i0 _) i3 (by linarith) (by linarith),
    integral_glue (integrable_cut hw) i4 (by linarith) (by linarith),
    integral_glue (i0 _) (i0 _) (by linarith) (by linarith), integral_cut (by simp)]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  field_simp; ring

theorem integral_gluedPres {η c d : ℝ} {r : ℝ → ℝ} (hη : 0 < η) (hr : IntegrableOn r (Ioo 0 1)) :
    (∀ a b, IntervalIntegrable (gluedPres c d r) volume a b) ∧
    ∫ t in (-(3 * η))..(1 + 3 * η), gluedPres c d r t = 3 * η * c + (∫ t in (0 : ℝ)..1, r t) + 3 * η * d := by
  have i0 : ∀ k : ℝ, ∀ c d, IntervalIntegrable (fun _ : ℝ ↦ k) volume c d :=
    fun k c d ↦ intervalIntegrable_const
  have i3 := intervalIntegrable_glue (c := 1) (integrable_cut hr) (i0 d)
  refine ⟨intervalIntegrable_glue (i0 c) i3, ?_⟩
  unfold gluedPres
  rw [integral_glue (i0 _) i3 (by linarith) (by linarith),
    integral_glue (integrable_cut hr) (i0 _) (by linarith) (by linarith), integral_cut (by simp)]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The discrete energy of a flow of particles, with bridges of duration `η` at both ends. -/
theorem discreteJ_le_of_flow {N : ℕ} {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η)
    {a A B b ra rA rB rb : ℕ → ℝ} {w r : ℕ → ℝ → ℝ}
    (hw : ∀ i ∈ Finset.Icc 1 N, IntegrableOn (w i) (Ioo 0 1))
    (hw2 : ∀ i ∈ Finset.Icc 1 N, IntegrableOn (fun t ↦ w i t ^ 2) (Ioo 0 1))
    (hB : ∀ i ∈ Finset.Icc 1 N, B i = A i + ∫ u in (0 : ℝ)..1, w i u)
    (hr : ∀ i ∈ Finset.Ico 1 N, IntegrableOn (r i) (Ioo 0 1))
    (ha : ∀ i ∈ Finset.Ico 1 N, a i ≤ a (i + 1) ∧ Cub (1 / (N + 1)) (a (i + 1) - a i) (ra i))
    (hA : ∀ i ∈ Finset.Ico 1 N, A i ≤ A (i + 1) ∧ Cub (1 / (N + 1)) (A (i + 1) - A i) (rA i))
    (hBB : ∀ i ∈ Finset.Ico 1 N, B i ≤ B (i + 1) ∧ Cub (1 / (N + 1)) (B (i + 1) - B i) (rB i))
    (hb : ∀ i ∈ Finset.Ico 1 N, b i ≤ b (i + 1) ∧ Cub (1 / (N + 1)) (b (i + 1) - b i) (rb i))
    (hmid : ∀ i ∈ Finset.Ico 1 N, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      A i + ∫ u in (0 : ℝ)..t, w i u ≤ A (i + 1) + ∫ u in (0 : ℝ)..t, w (i + 1) u ∧
      Cub (1 / (N + 1)) ((A (i + 1) + ∫ u in (0 : ℝ)..t, w (i + 1) u) - (A i + ∫ u in (0 : ℝ)..t, w i u)) (r i t)) :
    discreteJ N ε a b ≤ ENNReal.ofReal (1 / (2 * N) *
      ((1 + 4 * η) * (∑ i ∈ Finset.Icc 1 N, ((A i - a i) ^ 2 / η + (∫ t in (0 : ℝ)..1, w i t ^ 2) +
          (b i - B i) ^ 2 / η)) +
        Real.pi ^ 2 / 3 * (N + 1) * ∑ i ∈ Finset.Ico 1 N,
          (3 * η * (ra i + rA i) + (∫ t in (0 : ℝ)..1, r i t) + 3 * η * (rB i + rb i)))) := by
  have hsucc : ∀ i ∈ Finset.Ico 1 N, i ∈ Finset.Icc 1 N ∧ i + 1 ∈ Finset.Icc 1 N := fun i hi ↦ by
    simp only [Finset.mem_Ico, Finset.mem_Icc] at *; omega
  have hall : ∀ i ∈ Finset.Ico 1 N, ∀ᵐ t, gluedPath η (a i) (A i) (B i) (b i) (w i) t ≤
        gluedPath η (a (i + 1)) (A (i + 1)) (B (i + 1)) (b (i + 1)) (w (i + 1)) t ∧
      Cub (1 / (N + 1)) (gluedPath η (a (i + 1)) (A (i + 1)) (B (i + 1)) (b (i + 1)) (w (i + 1)) t -
        gluedPath η (a i) (A i) (B i) (b i) (w i) t) (gluedPres (ra i + rA i) (rB i + rb i) (r i) t) := by
    intro i hi
    have h1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff]
    filter_upwards [(ae_restrict_iff' measurableSet_I).1 (hmid i hi), h1] with t ht ht1
    obtain ⟨a1, a2⟩ := ha i hi
    obtain ⟨A1, A2⟩ := hA i hi
    obtain ⟨B1, B2⟩ := hBB i hi
    obtain ⟨b1, b2⟩ := hb i hi
    have bridge : ∀ {s x y x' y' rx ry : ℝ}, 0 ≤ s → s ≤ η → x ≤ x' → y ≤ y' →
        Cub (1 / (N + 1)) (x' - x) rx → Cub (1 / (N + 1)) (y' - y) ry →
        x + s * ((y - x) / η) ≤ x' + s * ((y' - x') / η) ∧
        Cub (1 / (N + 1)) (x' + s * ((y' - x') / η) - (x + s * ((y - x) / η))) (rx + ry) := by
      intro s x y x' y' rx ry s0 s1 hx hy cx cy
      have t0 : 0 ≤ s / η := by positivity
      have t1 : s / η ≤ 1 := (div_le_one hη).2 s1
      have e : x' + s * ((y' - x') / η) - (x + s * ((y - x) / η)) =
          (x' - x) + s / η * ((y' - y) - (x' - x)) := by field_simp; ring
      refine ⟨sub_nonneg.1 ?_, e ▸ cx.combo cy t0 t1⟩
      rw [e]
      nlinarith [mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 hx), mul_nonneg t0 (sub_nonneg.2 hy)]
    unfold gluedPath gluedPres
    split_ifs with c1 c2 c3 c4 c5 c6 c7
    all_goals first | (exfalso; linarith) | skip
    · exact ⟨a1, a2.mono (by linarith [A2.nonneg])⟩
    · exact bridge (by linarith) (by linarith) a1 A1 a2 A2
    · have hI : t ∈ Ioo (0 : ℝ) 1 := ⟨not_le.1 ‹¬t ≤ 0›, lt_of_le_of_ne ‹t ≤ 1› ht1⟩
      rw [integral_cut (Ioo_subset_Icc_self hI), integral_cut (Ioo_subset_Icc_self hI), indicator_of_mem hI]
      exact ht hI
    · exact bridge (by linarith) (by linarith) B1 b1 B2 b2
    · exact ⟨b1, b2.mono (by linarith [B2.nonneg])⟩
  have hprim := fun i hi ↦ prim_glued (a := a i) (b := b i) hη (hw i hi) (hB i hi)
  refine (discreteJ_le_of_path hε hη (fun i hi ↦ (hprim i hi).integrable)
    (fun i hi ↦ (integral_gluedVel_sq hη (hw2 i hi)).1) (fun i hi ↦ (hprim i hi).sub_eq)
    (fun i _ t ht ↦ by simp [gluedPath, ht])
    (fun i _ t ht ↦ ?_) (fun i hi ↦ (integral_gluedPres (c := ra i + rA i) (d := rB i + rb i) hη (hr i hi)).1)
    (fun i hi ↦ (hall i hi).mono fun t h ↦ h.1) (fun i hi ↦ (hall i hi).mono fun t h ↦ h.2)).trans (le_of_eq ?_)
  · rcases ht.eq_or_lt with h | h
    · subst h
      simp only [gluedPath]
      rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_pos le_rfl]
      field_simp; ring
    · simp only [gluedPath]
      rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_neg (not_le.2 h)]
  · rw [Finset.sum_congr rfl fun i hi ↦ (integral_gluedVel_sq hη (hw2 i hi)).2,
      Finset.sum_congr rfl fun i hi ↦ (integral_gluedPres hη (hr i hi)).2]

end Hciz

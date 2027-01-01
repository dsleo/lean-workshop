import ShallowRelu.Handover
import ShallowRelu.Masses
import ShallowRelu.Halves

/-! # Balanced labels: the two classes are fitted at rate `1/√n` -/

open MeasureTheory Filter Topology Set
open scoped Classical InnerProductSpace

namespace ShallowRelu
variable {n p d : ℕ} {x : Fin n → Vec d} {y : Fin n → ℝ} {θ : ℝ → Params p d} {s : ℝ → Fin p → Fin n → ℝ}

/-- The weight `yᵢ²` of an example of sign `σ`. -/
noncomputable def wt (y : Fin n → ℝ) (σ : ℝ) (i : Fin n) : ℝ := if 0 < σ * y i then y i ^ 2 else 0

theorem wt_nonneg (σ : ℝ) (i : Fin n) : 0 ≤ wt y σ i := by unfold wt; split_ifs <;> positivity

/-- A neuron is unbalanced if its active examples do not carry about half of the weights. -/
def Unbalanced (x : Fin n → Vec d) (y : Fin n → ℝ) (σ δ : ℝ) (q : ℝ × Vec d) : Prop :=
  2 * δ * ∑ i, wt y σ i < |∑ i, wt y σ i * sg ⟪q.2, x i⟫_ℝ|

theorem sum_act {σ : ℝ} (hσ : σ ^ 2 = 1) {q : ℝ × Vec d} (hq : 0 < σ * q.1) :
    ∑ i ∈ act x y σ q, (σ * y i) ^ 2 = (∑ i, wt y σ i + ∑ i, wt y σ i * sg ⟪q.2, x i⟫_ℝ) / 2 := by
  rw [act, Finset.sum_filter, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h1 : 0 < σ * y i <;> by_cases h2 : 0 < ⟪q.2, x i⟫_ℝ <;>
    simp [wt, sg, h1, h2, hq, mul_pow, hσ]

theorem sq_near {a b η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (h : |b - a| ≤ η / 3 * |a|) :
    (1 - η) * a ^ 2 ≤ b ^ 2 ∧ b ^ 2 ≤ (1 + η) * a ^ 2 := by
  have h2 : (1 - η / 3) * |a| ≤ |b| := by
    have := abs_sub_abs_le_abs_sub a b
    rw [abs_sub_comm] at this; linarith
  have h3 : |b| ≤ (1 + η / 3) * |a| := by
    have := abs_sub_abs_le_abs_sub b a; linarith
  have h4 := sq_nonneg |a|
  rw [← sq_abs a, ← sq_abs b]
  constructor
  · refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg (by linarith) (abs_nonneg _)) h2 2)
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) h4
  · refine (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) h4

set_option maxHeartbeats 2000000 in
/-- One class is fitted at rate `1/√n`. -/
theorem IsGradientFlow.class_fit (h : IsGradientFlow x y θ s) (hr : NoReactivation x θ)
    (ho : OrthogonalInputs x) (hx : ∀ i, ‖x i‖ = 1) (hn : 0 < n) (hp : 0 < p) (ha : ∀ j, (θ 0 j).1 ≠ 0)
    (hb : ∀ j, ‖(θ 0 j).2‖ ≤ |(θ 0 j).1|) {cy Cy : ℝ} (hcy : 0 < cy) (hy1 : ∀ i, cy ≤ |y i|)
    (hy2 : ∀ i, |y i| ≤ Cy) {T : ℝ} (hT : 0 ≤ T)
    (hext : ∀ j i, (0 < (θ 0 j).1 * y i → relu ⟪(θ 0 j).2, x i⟫_ℝ ≤ relu ⟪(θ T j).2, x i⟫_ℝ) ∧
      ((θ 0 j).1 * y i < 0 → ⟪(θ T j).2, x i⟫_ℝ ≤ 0))
    {σ : ℝ} (hσ : σ ^ 2 = 1) (hI : (cls y σ).Nonempty) {β η ρ δ Λ τ m : ℝ} (hβ : 0 < β)
    (hcard : β * n ≤ (cls y σ).card) (hη : 0 < η) (hη1 : η ≤ 1 / 40) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 4)
    (hm : 0 < m) (hδ : 0 < δ) (hδη : 2 * δ ≤ η) (hδΛ : 2 * δ * Λ ≤ η)
    (hu : ∀ j i, √n * relu ⟪(θ T j).2, x i⟫_ℝ ≤ 5 * η * cy / Cy * |(θ 0 j).1|)
    (hw : ∀ j, |(θ T j).1 - (θ 0 j).1| ≤ η / 3 * |(θ 0 j).1|)
    (hconc : ∀ i, |(1 / p) * ∑ j, (if 0 < σ * (θ 0 j).1 ∧ 0 < ⟪(θ 0 j).2, x i⟫_ℝ then (θ 0 j).1 ^ 2 else 0) - m| ≤
      η * m)
    (hbad : (1 / p) * ∑ j, (if Unbalanced x y σ δ (θ 0 j) then (θ 0 j).1 ^ 2 else 0) ≤ τ)
    (hB : m / (2 * (cy * √β) * √n) ≤ ρ / 20) (hΛ : Real.log (12 * Cy * √n / m) + 1 ≤ Λ)
    (hγ : Real.exp (15 / ρ) * (10 * η + 2 * (m / (2 * (cy * √β) * √n)) / ρ * Λ) ≤ ρ / 20)
    (hτ1 : 2 * τ ≤ η * m) (hτ2 : 2 * τ * Real.exp (2 * Λ) * (√n * (2 * Cy) / (2 * cy)) ≤ η * m)
    (hρs : 2 * ρ * Cy ≤ 1 * (cy * √β) / 128 / 2)
    (hρc : 4 / (1 * (cy * √β) / 128) * (2 * ρ * Cy + 2 * ρ * Cy * Cy / (1 * (cy * √β) / 128)) <
      cy / (12 * (2 * Cy))) :
    ∃ t₁, 0 ≤ t₁ ∧ ∃ E₁ > 0, ∃ E₂ > 0, ∀ t, t₁ ≤ t →
      E₁ * Real.exp (-(720 * Cy / √n) * t) ≤ ∑ i ∈ cls y σ, residual x y (θ t) i ^ 2 ∧
      ∑ i ∈ cls y σ, residual x y (θ t) i ^ 2 ≤ E₂ * Real.exp (-(cy * √β / 64 / √n) * t) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hnn : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn'.le
  have hCy : 0 < Cy := by obtain ⟨i, _⟩ := hI; exact hcy.trans_le ((hy1 i).trans (hy2 i))
  have hy0 : ∀ i, y i ≠ 0 := fun i ↦ abs_pos.1 (hcy.trans_le (hy1 i))
  have hσabs : |σ| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hσ, one_pow]
  have hz : ∀ i ∈ cls y σ, σ * y i = |y i| := fun i hi ↦ by
    have h1 : 0 < σ * y i := by simpa [cls] using hi
    rw [← abs_of_pos h1, abs_mul, hσabs, one_mul]
  have hc := h.classFlow hr ho hx hn hp hy0 ha hb hT (fun j i ↦ (hext j i).2) hσ
  -- the total weight of the class
  set Q := ∑ i, wt y σ i
  have hQ : Q = ∑ i ∈ cls y σ, y i ^ 2 := by simp [Q, wt, cls, Finset.sum_filter]
  have hQ1 : β * n * cy ^ 2 ≤ Q := by
    calc _ ≤ (cls y σ).card * cy ^ 2 := by gcongr
      _ = ∑ _i ∈ cls y σ, cy ^ 2 := by simp
      _ ≤ _ := by
          rw [hQ]
          exact Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs (y i)]; exact pow_le_pow_left₀ hcy.le (hy1 i) 2
  have hQ2 : Q ≤ n * Cy ^ 2 := by
    rw [hQ]
    calc _ ≤ ∑ _i ∈ cls y σ, Cy ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs (y i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hy2 i) 2
      _ = (cls y σ).card * Cy ^ 2 := by simp
      _ ≤ _ := by gcongr; exact_mod_cast hc.card
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ1
  set W := √(2 * Q) / n
  have hW : 0 < W := by positivity
  have hW2 : (n * W) ^ 2 = 2 * Q := by
    simp only [W]; rw [mul_div_cancel₀ _ hn'.ne', Real.sq_sqrt (by positivity)]
  have hnW : √n * W = √(2 * Q) / √n := by
    simp only [W]; rw [← mul_div_assoc, div_eq_div_iff hn'.ne' hsn.ne']; linear_combination √(2 * Q) * hnn
  have hW₁ : cy * √β ≤ √n * W := by
    rw [hnW, le_div_iff₀ hsn]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, mul_pow, Real.sq_sqrt hβ.le, Real.sq_sqrt hn'.le]
    linarith
  have hW₂ : √n * W ≤ 2 * Cy := by
    rw [hnW, div_le_iff₀ hsn]
    apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hn'.le]
    nlinarith [sq_nonneg Cy]
  have hNW : (n : ℝ) * W = √n * (√n * W) := by rw [← mul_assoc, hnn]
  -- the rates
  have rsq : ∀ j, 0 < σ * (θ 0 j).1 → (n * rate n (fun i ↦ σ * y i) (act x y σ (θ 0 j))) ^ 2 =
      (Q + ∑ i, wt y σ i * sg ⟪(θ 0 j).2, x i⟫_ℝ) / 2 := by
    intro j hj
    rw [mul_pow, ← hc.sum_sq_eq j]; exact sum_act hσ hj
  have rnn : ∀ j, 0 ≤ rate n (fun i ↦ σ * y i) (act x y σ (θ 0 j)) := fun j ↦ by unfold rate; positivity
  have hrW : ∀ j, rate n (fun i ↦ σ * y i) (act x y σ (θ 0 j)) ≤ W := by
    intro j
    simp only [rate, W]
    gcongr
    calc _ ≤ ∑ i ∈ cls y σ, (σ * y i) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (hc.sub j) fun _ _ _ ↦ sq_nonneg _
      _ = Q := by rw [hQ]; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, hσ, one_mul]
      _ ≤ _ := by linarith
  have mem : ∀ j i, i ∈ act x y σ (θ 0 j) → 0 < σ * y i ∧ 0 < σ * (θ 0 j).1 ∧ 0 < ⟪(θ 0 j).2, x i⟫_ℝ :=
    fun j i hi ↦ by simpa [act] using hi
  have hr1 : ∀ j i, i ∈ act x y σ (θ 0 j) → cy / n ≤ rate n (fun i ↦ σ * y i) (act x y σ (θ 0 j)) := by
    intro j i hi
    unfold rate
    gcongr
    apply Real.le_sqrt_of_sq_le
    calc cy ^ 2 ≤ (σ * y i) ^ 2 := by
          rw [hz i (hc.sub j hi)]; exact pow_le_pow_left₀ hcy.le (hy1 i) 2
      _ ≤ _ := Finset.single_le_sum (f := fun i ↦ (σ * y i) ^ 2) (fun _ _ ↦ sq_nonneg _) hi
  have hgood : ∀ j i, i ∈ act x y σ (θ 0 j) → ¬ Unbalanced x y σ δ (θ 0 j) →
      (1 - 2 * δ) * W ≤ 2 * rate n (fun i ↦ σ * y i) (act x y σ (θ 0 j)) ∧
      2 * rate n (fun i ↦ σ * y i) (act x y σ (θ 0 j)) ≤ (1 + 2 * δ) * W := by
    intro j i hi hub
    have h1 := rsq j (mem j i hi).2.1
    have h2 := abs_le.1 (not_lt.1 hub)
    set ω := rate n (fun i ↦ σ * y i) (act x y σ (θ 0 j))
    have h0 : 0 ≤ ω := rnn j
    have hd : δ * Q ≤ Q := by nlinarith
    have hdd : δ ^ 2 * Q ≤ δ / 2 * Q := by nlinarith
    constructor
    · have : (1 - 2 * δ) * (n * W) ≤ 2 * (n * ω) := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow _ ((n : ℝ) * W), mul_pow _ ((n : ℝ) * ω), hW2, h1]
        nlinarith [h2.1, mul_pos hδ hQ0]
      exact le_of_mul_le_mul_left (by linarith) hn'
    · have : 2 * (n * ω) ≤ (1 + 2 * δ) * (n * W) := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow _ ((n : ℝ) * W), mul_pow _ ((n : ℝ) * ω), hW2, h1]
        nlinarith [h2.2, mul_pos hδ hQ0, sq_nonneg δ]
      exact le_of_mul_le_mul_left (by linarith) hn'
  -- the weights at time `T`
  have hasq : ∀ j, (1 - η) * (θ 0 j).1 ^ 2 ≤ (σ * (θ T j).1) ^ 2 ∧
      (σ * (θ T j).1) ^ 2 ≤ (1 + η) * (θ 0 j).1 ^ 2 := by
    intro j
    rw [mul_pow, hσ, one_mul]
    exact sq_near hη.le (by linarith) (hw j)
  have hsum : ∀ i ∈ cls y σ, ∑ j, (if 0 < σ * (θ 0 j).1 ∧ 0 < ⟪(θ 0 j).2, x i⟫_ℝ then (θ 0 j).1 ^ 2 else 0) =
      ∑ j with i ∈ act x y σ (θ 0 j), (θ 0 j).1 ^ 2 := by
    intro i hi
    have hi' : 0 < σ * y i := by simpa [cls] using hi
    rw [Finset.sum_filter]
    simp [act, hi']
  set B := m / (2 * n * W)
  have hB0 : 0 < B := by positivity
  have hB2 : B ≤ m / (2 * (cy * √β) * √n) := by
    simp only [B]
    rw [show 2 * (n : ℝ) * W = 2 * (√n * W) * √n by rw [mul_assoc, hNW]; ring]
    gcongr
  have hB1 : Real.log (3 / B) + 1 ≤ Λ := by
    suffices h3 : 3 / B ≤ 12 * Cy * √n / m by
      linarith [Real.log_le_log (by positivity) h3]
    simp only [B]
    rw [show 2 * (n : ℝ) * W = 2 * (√n * W) * √n by rw [mul_assoc, hNW]; ring, div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hW₂ hsn.le]) hm.le
  have mono : ∀ (S : Finset (Fin p)) (f g : Fin p → ℝ), (∀ j, f j ≤ g j) →
      (1 / (p : ℝ)) * ∑ j ∈ S, f j ≤ (1 / p) * ∑ j ∈ S, g j := fun S f g hfg ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hfg j) (by positivity)
  have hmass : ∀ i ∈ cls y σ, ∀ L, 0 ≤ L → L ≤ (Real.log (3 / B) + 1) / W → _ := fun i hi L hL hL2 ↦
    mass_bounds (N := (n : ℝ)) (P := (p : ℝ)) (A := fun j ↦ act x y σ (θ 0 j)) (z := fun i ↦ σ * y i)
      (a := fun j ↦ σ * (θ T j).1) (i := i) (bad := fun j ↦ Unbalanced x y σ δ (θ 0 j)) (W := W) (m := m)
      (η := η) (δ := 2 * δ) (τ := 2 * τ) (c := cy) (L := L) (Λ := Λ) hn' hp' hW hm hη (by linarith) hcy hδη
      (by positivity) hδΛ hL (by rw [le_div_iff₀ hW] at hL2; linarith) (fun j hj ↦ ⟨hr1 j i hj, hrW j⟩)
      (fun j hj ↦ hgood j i hj) (by
        have h1 := (abs_le.1 (hconc i)).1
        rw [hsum i hi] at h1
        have h2 : (1 - 4 * η) * m ≤ (1 / (p : ℝ)) * ∑ j with i ∈ act x y σ (θ 0 j), (σ * (θ T j).1) ^ 2 := by
         calc _ ≤ (1 - η) * ((1 - η) * m) := by nlinarith [mul_pos hη hm]
          _ ≤ (1 - η) * ((1 / p) * ∑ j with i ∈ act x y σ (θ 0 j), (θ 0 j).1 ^ 2) := by
              exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ = (1 / p) * ∑ j with i ∈ act x y σ (θ 0 j), (1 - η) * (θ 0 j).1 ^ 2 := by
              rw [← Finset.mul_sum]; ring
          _ ≤ _ := mono _ _ _ fun j ↦ (hasq j).1
        convert h2) (by
        have h1 := (abs_le.1 (hconc i)).2
        rw [hsum i hi] at h1
        have h2 : (1 / (p : ℝ)) * ∑ j with i ∈ act x y σ (θ 0 j), (σ * (θ T j).1) ^ 2 ≤ (1 + 4 * η) * m := by
         calc _ ≤ (1 / (p : ℝ)) * ∑ j with i ∈ act x y σ (θ 0 j), (1 + η) * (θ 0 j).1 ^ 2 :=
              mono _ _ _ fun j ↦ (hasq j).2
          _ = (1 + η) * ((1 / p) * ∑ j with i ∈ act x y σ (θ 0 j), (θ 0 j).1 ^ 2) := by
              rw [← Finset.mul_sum]; ring
          _ ≤ (1 + η) * ((1 + η) * m) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ ≤ _ := by nlinarith [mul_pos hη hm]
        convert h2) (by
        calc _ ≤ (1 / p) * ∑ j, 2 * (if Unbalanced x y σ δ (θ 0 j) then (θ 0 j).1 ^ 2 else 0) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [Finset.sum_filter]
              refine Finset.sum_le_sum fun j _ ↦ ?_
              by_cases hu : Unbalanced x y σ δ (θ 0 j)
              · have h1 := (hasq j).2
                have h2 := sq_nonneg (θ 0 j).1
                split_ifs
                · nlinarith
                · positivity
              · simp [hu]
          _ ≤ 2 * τ := by rw [← Finset.mul_sum]; linarith) hτ1 (by
        refine le_trans ?_ hτ2
        have hτ0 : 0 ≤ τ := le_trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ by
          split_ifs <;> positivity)) hbad
        rw [hNW]
        gcongr)
  have hbT : ∀ j i, i ∈ act x y σ (θ 0 j) → |(θ 0 j).1| / 2 ≤ σ * (θ T j).1 := by
    intro j i hi
    have h1 := hc.b_pos T le_rfl j ⟨i, hi⟩
    have h2 : σ * (θ T j).1 = |(θ T j).1| := by rw [← abs_of_pos h1, abs_mul, hσabs, one_mul]
    have h3 := abs_sub_abs_le_abs_sub (θ 0 j).1 (θ T j).1
    rw [abs_sub_comm] at h3
    have h4 := hw j
    have h5 := abs_nonneg (θ 0 j).1
    rw [h2]; nlinarith
  have hZ : ∀ i ∈ cls y σ, σ * y i ≤ Cy := fun i hi ↦ (hz i hi).trans_le (hy2 i)
  obtain ⟨t₁, ht₁, E₁, hE₁, E₂, hE₂, key⟩ := hc.class_rate hI (η := 10 * η) (ρ := ρ) (B := B) (W := W)
    (cy := cy) (Z := Cy) (s₀ := 1) (w₁ := cy * √β) (w₂ := 2 * Cy) (by positivity) (by linarith) hρ hρ1 hB0
    (hB2.trans hB) hcy one_pos (by positivity) (by positivity) hW₁ hW₂ (fun i hi ↦ (hy1 i).trans_eq (hz i hi).symm)
    hZ hrW (fun j i hi ↦ by
      obtain ⟨m1, m2, m3⟩ := mem j i hi
      have h1 : 0 < (θ 0 j).1 * y i := by
        have : (θ 0 j).1 * y i = (σ * y i) * (σ * (θ 0 j).1) := by
          linear_combination (-(θ 0 j).1 * y i) * hσ
        rw [this]; positivity
      refine lt_of_lt_of_le ?_ ((hext j i).1 h1)
      simpa [relu] using m3) (fun j i hi ↦ by
      have hω := hc.rate_pos hi
      have h1 := hc.rate_le hCy.le hZ j
      have h2 := hu j i
      have h3 := hbT j i hi
      have h4 : cy ≤ σ * y i := (hy1 i).trans_eq (hz i (hc.sub j hi)).symm
      have h5 := relu_nonneg ⟪(θ T j).2, x i⟫_ℝ
      set ω := rate n (fun i ↦ σ * y i) (act x y σ (θ 0 j))
      have h6 : n * ω ≤ Cy * √n := by
        rw [le_div_iff₀ hsn] at h1
        calc n * ω = √n * (ω * √n) := by rw [mul_left_comm, hnn]; ring
          _ ≤ √n * Cy := by gcongr
          _ = _ := mul_comm _ _
      rw [le_div_iff₀ (by positivity)]
      calc _ ≤ relu ⟪(θ T j).2, x i⟫_ℝ * (Cy * √n) := by gcongr
        _ = Cy * (√n * relu ⟪(θ T j).2, x i⟫_ℝ) := by ring
        _ ≤ Cy * (5 * η * cy / Cy * |(θ 0 j).1|) := by gcongr
        _ = 10 * η * (|(θ 0 j).1| / 2) * cy := by field_simp; ring
        _ ≤ _ := by
            have h7 : 0 ≤ 10 * η * (|(θ 0 j).1| / 2) := by positivity
            have h8 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 10 * η)
            exact mul_le_mul h8 h4 hcy.le (h7.trans h8)) (fun i hi L h1 h2 ↦ ⟨(hmass i hi L h1 h2).1, (hmass i hi L h1 h2).2.1⟩)
    (fun i hi L h1 h2 ↦ by
      refine le_trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ 1 - 10 * η)
        (by positivity : 0 ≤ m * Real.exp (W * L)))) (le_of_eq_of_le (by ring) (hmass i hi L h1 h2).2.2)
      simp only [B]; field_simp) (by
      refine le_trans ?_ hγ
      have : Real.log (3 / B) ≤ Λ := by linarith
      have h0 : 0 ≤ Real.log (3 / B) := Real.log_nonneg (by rw [one_le_div hB0]; linarith [hB2.trans hB])
      gcongr) hρs hρc
  have e1 : ∀ t, ∑ i ∈ cls y σ, (σ * residual x y (θ t) i) ^ 2 = ∑ i ∈ cls y σ, residual x y (θ t) i ^ 2 :=
    fun t ↦ Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, hσ, one_mul]
  have e2 : ∀ a t : ℝ, Real.exp (-a * (t - t₁)) = Real.exp (a * t₁) * Real.exp (-a * t) := fun a t ↦ by
    rw [← Real.exp_add]; congr 1; ring
  refine ⟨t₁, hT.trans ht₁, E₁ * Real.exp (720 * Cy / √n * t₁), by positivity,
    E₂ * Real.exp (cy * √β / 64 / √n * t₁), by positivity, fun t ht ↦ ?_⟩
  have k := key t ht
  rw [e1, e2, e2, one_mul, ← mul_assoc, ← mul_assoc] at k
  exact k

/-- Two-sided exponential bounds on the loss give two-sided bounds on the average curvature. -/
theorem IsGradientFlow.average_of_bounds (h : IsGradientFlow x y θ s) (hn : 0 < n) {a b t₁ E₁ E₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht₁ : 0 ≤ t₁) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
    (hS : ∀ t, t₁ ≤ t → E₁ * Real.exp (-a * t) ≤ ∑ i, residual x y (θ t) i ^ 2 ∧
      ∑ i, residual x y (θ t) i ^ 2 ≤ E₂ * Real.exp (-b * t)) :
    Tendsto (fun t ↦ loss x y (θ t)) atTop (𝓝 0) ∧
      ∀ᶠ t in atTop, b / 2 ≤ averageCurvature x y θ s t ∧ averageCurvature x y θ s t ≤ 2 * a := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set k := 1 / (2 * (n : ℝ))
  have hk : 0 < k := by positivity
  have hL : ∀ t, loss x y (θ t) = k * ∑ i, residual x y (θ t) i ^ 2 := fun t ↦ by
    simp [loss, k]
  have h0 : loss x y (θ 0) ≠ 0 := by
    have h1 := h.loss_antitone le_rfl ht₁
    have h2 : 0 < loss x y (θ t₁) := by
      rw [hL]; exact mul_pos hk (lt_of_lt_of_le (by positivity) (hS t₁ le_rfl).1)
    exact (h2.trans_le h1).ne'
  constructor
  · have h1 : Tendsto (fun t : ℝ ↦ k * (E₂ * Real.exp (-b * t))) atTop (𝓝 (k * (E₂ * 0))) :=
      ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hb))).const_mul _).const_mul _
    rw [mul_zero, mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun t ↦ loss_nonneg _) ?_
    filter_upwards [eventually_ge_atTop t₁] with t ht
    rw [hL]; exact mul_le_mul_of_nonneg_left (hS t ht).2 hk.le
  · have lim : ∀ c : ℝ, Tendsto (fun t : ℝ ↦ c / t) atTop (𝓝 0) := fun c ↦ tendsto_const_nhds.div_atTop tendsto_id
    set l := Real.log (loss x y (θ 0))
    filter_upwards [eventually_ge_atTop t₁, eventually_gt_atTop 0,
      (lim (l - Real.log (k * E₂))).eventually (eventually_gt_nhds (by linarith : -(b / 2) < 0)),
      (lim (l - Real.log (k * E₁))).eventually (eventually_lt_nhds ha)] with t ht ht0 h3 h4
    have h5 := h.loss_pos h0 ht0.le
    have e : ∀ E r : ℝ, 0 < E → Real.log (k * (E * Real.exp (-r * t))) = Real.log (k * E) - r * t := by
      intro E r hE
      rw [← mul_assoc, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring
    have h6 : Real.log (loss x y (θ t)) ≤ Real.log (k * E₂) - b * t := by
      rw [← e _ _ hE₂]; apply Real.log_le_log h5
      rw [hL]; exact mul_le_mul_of_nonneg_left (hS t ht).2 hk.le
    have h7 : Real.log (k * E₁) - a * t ≤ Real.log (loss x y (θ t)) := by
      rw [← e _ _ hE₁]; apply Real.log_le_log (by positivity)
      rw [hL]; exact mul_le_mul_of_nonneg_left (hS t ht).1 hk.le
    rw [averageCurvature, (h.log_loss h0 ht0.le).2, one_div, inv_mul_eq_div, le_div_iff₀ ht0, div_le_iff₀ ht0]
    rw [lt_div_iff₀ ht0] at h3
    rw [div_lt_iff₀ ht0] at h4
    constructor <;> linarith

end ShallowRelu

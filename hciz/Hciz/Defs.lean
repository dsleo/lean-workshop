import Mathlib

/-!
# Definitions

The variational problem for the HCIZ integral and its particle discretization, from A. Maillard and
J.-C. Mourrat, *Efficient computation of the asymptotics of extensive-rank HCIZ integrals*
(arXiv:2609.07771v1), Section 1. Infima are taken in `[0, ∞]`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Hciz

/-- **Definition 1.1** (admissible trajectories). `ρ t` is a probability density for every `t ∈ (0, 1)`,
`∫∫ |v| ρ < ∞`, the continuity equation `∂ₜρ + ∂ₓ(ρ v) = 0` holds in the sense of distributions on
`(0, 1) × ℝ`, and `ρ t dx` converges weakly to `μ` at time `0` and to `ν` at time `1`. Only the values of
`ρ` and `v` at times in `(0, 1)` matter. -/
structure IsAdmissible (μ ν : Measure ℝ) (ρ v : ℝ → ℝ → ℝ) : Prop where
  measurable_density : Measurable (Function.uncurry ρ)
  measurable_velocity : Measurable (Function.uncurry v)
  nonneg : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, 0 ≤ ρ t x
  mass : ∀ t ∈ Ioo (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (ρ t x) = 1
  integrable : ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (|v t x| * ρ t x) < ∞
  continuity_equation : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo (0 : ℝ) 1 ×ˢ univ →
    ∫ t in Ioo (0 : ℝ) 1, ∫ x,
      (deriv (fun s ↦ φ (s, x)) t + v t x * deriv (fun y ↦ φ (t, y)) x) * ρ t x = 0
  tendsto_zero : ∀ f : ℝ → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
    Tendsto (fun t ↦ ∫ x, f x * ρ t x) (𝓝[>] 0) (𝓝 (∫ x, f x ∂μ))
  tendsto_one : ∀ f : ℝ → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
    Tendsto (fun t ↦ ∫ x, f x * ρ t x) (𝓝[<] 1) (𝓝 (∫ x, f x ∂ν))

/-- The functional `G(ρ, v) = ½ ∫₀¹ ∫ (v² + π²/3 ρ²) ρ dx dt`. -/
noncomputable def energy (ρ v : ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  2⁻¹ * ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x,
    ENNReal.ofReal ((v t x ^ 2 + Real.pi ^ 2 / 3 * ρ t x ^ 2) * ρ t x)

/-- `J(μ, ν)`, the infimum of `G` over the admissible trajectories from `μ` to `ν`. -/
noncomputable def J (μ ν : Measure ℝ) : ℝ≥0∞ :=
  ⨅ (ρ : ℝ → ℝ → ℝ) (v : ℝ → ℝ → ℝ) (_ : IsAdmissible μ ν ρ v), energy ρ v

/-- The points `q 1, …, q N` are quantiles of `μ` at the levels `i / (N + 1)`: the constraint (H1). Where
the distribution function is flat such a point is not unique, and any choice is allowed. -/
def IsQuantileGrid (μ : Measure ℝ) (N : ℕ) (q : ℕ → ℝ) : Prop :=
  ∀ i ∈ Finset.Icc 1 N, μ (Iic (q i)) = ENNReal.ofReal (i / (N + 1))

/-- The set `Adm_N`: positions `x i` and continuous velocities `v i` of the particles `i = 1, …, N` on
`[0, 1]`, from `a i` to `b i`, that never cross. Values at other indices are ignored. -/
structure IsDiscreteAdmissible (N : ℕ) (a b : ℕ → ℝ) (x v : ℕ → ℝ → ℝ) : Prop where
  continuous_velocity : ∀ i ∈ Finset.Icc 1 N, ContinuousOn (v i) (Icc 0 1)
  start : ∀ i ∈ Finset.Icc 1 N, x i 0 = a i
  finish : ∀ i ∈ Finset.Icc 1 N, x i 1 = b i
  noncrossing : ∀ i ∈ Finset.Ico 1 N, ∀ t ∈ Icc (0 : ℝ) 1, x i t ≤ x (i + 1) t
  integral_velocity : ∀ i ∈ Finset.Icc 1 N, ∀ t ∈ Icc (0 : ℝ) 1, x i t = x i 0 + ∫ s in (0 : ℝ)..t, v i s

/-- The discrete functional `G_{N,ε}`. The term of the last particle has no pressure, because of the
convention `x (N + 1) = +∞`. -/
noncomputable def discreteEnergy (N : ℕ) (ε : ℝ) (x v : ℕ → ℝ → ℝ) : ℝ :=
  1 / (2 * N) * ((∑ i ∈ Finset.Icc 1 N, ∫ t in (0 : ℝ)..1, v i t ^ 2) +
    ∑ i ∈ Finset.Ico 1 N, ∫ t in (0 : ℝ)..1,
      Real.pi ^ 2 / (3 * (N + 1) ^ 2) * ((x (i + 1) t - x i t + ε / (N + 1)) ^ 2)⁻¹)

/-- `J_{N,ε}`, the infimum of `G_{N,ε}` over `Adm_N`, for the end points `a` and `b`. -/
noncomputable def discreteJ (N : ℕ) (ε : ℝ) (a b : ℕ → ℝ) : ℝ≥0∞ :=
  ⨅ (x : ℕ → ℝ → ℝ) (v : ℕ → ℝ → ℝ) (_ : IsDiscreteAdmissible N a b x v),
    ENNReal.ofReal (discreteEnergy N ε x v)

end Hciz

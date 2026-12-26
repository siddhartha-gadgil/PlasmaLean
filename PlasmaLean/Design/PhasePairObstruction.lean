/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.GrazingLaunchHolonomy
public import Mathlib.Topology.Sequences
import all PlasmaLean.Design.GrazingLaunchHolonomy
import Mathlib.Tactic

/-! # Phase comparison for adaptive grazing distributions

N-378 subtracts the cleared boundary equations at two fast phases of the
same shaped-wall cell. This module verifies the first-order extraction,
the limiting comparison, and the order-independent reserve of positive
repaired lobes. Curved geometry and PDE compatibility are in the note.
-/

public section
noncomputable section
namespace PlasmaLean.Design.PhasePairObstruction
open Filter Set MeasureTheory
open scoped Topology
open GrazingLaunchHolonomy (azimuthMoment moment_recurrence)

/-- For a cosine wall mode of meridional frequency `j`, the curvature
contribution `∂θ(h+hθθ)` is `j*(j²-1)` times its amplitude. The first
meridional harmonic therefore sees only the magnetic potential term. -/
theorem first_meridian_mode (h U : ℝ) :
    (1 : ℝ) * (1 ^ 2 - 1) * h + 25 * 1 * U = 25 * U := by ring

/-- At the quarter-period displaced fast phases the selected sine
coefficient has full contrast, independently of meridional position. -/
theorem mode_contrast (θ : ℝ) :
    Real.sin (θ - 25 * ((θ - Real.pi / 2) / 25)) -
      Real.sin (θ - 25 * ((θ + Real.pi / 2) / 25)) = 2 := by
  have p : θ - 25 * ((θ - Real.pi / 2) / 25) = Real.pi / 2 := by ring
  have m : θ - 25 * ((θ + Real.pi / 2) / 25) = -(Real.pi / 2) := by ring
  rw [p, m, Real.sin_neg, Real.sin_pi_div_two]
  norm_num

/-- Vary both the first-order differential and the coefficient vector
when comparing the two physical frames in a common coordinate chart. -/
theorem first_order_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d₁ d₂ : E →L[ℝ] ℝ) (v₁ v₂ : E) :
    ‖d₁ v₁ - d₂ v₂‖ ≤ ‖d₁ - d₂‖ * ‖v₁‖ + ‖d₂‖ * ‖v₁ - v₂‖ := by
  calc
    ‖d₁ v₁ - d₂ v₂‖ = ‖(d₁ - d₂) v₁ + d₂ (v₁ - v₂)‖ := by
      rw [sub_apply, map_sub]
      congr 1
      ring
    _ ≤ ‖(d₁ - d₂) v₁‖ + ‖d₂ (v₁ - v₂)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add ((d₁ - d₂).le_opNorm v₁) (d₂.le_opNorm (v₁ - v₂))

/-- Differences between the two normalized residuals force a vanishing
second pitch coefficient when their geometry contrasts survive. -/
theorem phase_pair_limit {A B U V error : ℕ → ℝ} {a b u : ℝ}
    (ha : Tendsto A atTop (𝓝 a)) (hb : Tendsto B atTop (𝓝 b))
    (hu : Tendsto U atTop (𝓝 u)) (hv : Tendsto V atTop (𝓝 u))
    (he : Tendsto error atTop (𝓝 0)) (separated : a ≠ b)
    (residual : ∀ n, 2 * (A n * U n - B n * V n) + error n = 0) : u = 0 := by
  have first := (((tendsto_const_nhds (x := (2 : ℝ))).mul
    ((ha.mul hu).sub (hb.mul hv))).add he)
  have second : Tendsto (fun n => 2 * (A n * U n - B n * V n) + error n)
      atTop (𝓝 0) := by simpa only [residual] using (tendsto_const_nhds (x := (0 : ℝ)))
  have eq := tendsto_nhds_unique first second
  apply (mul_eq_zero.mp (show (a - b) * u = 0 by linarith)).resolve_left
  exact sub_ne_zero.mpr separated

/-- The cosine-square azimuthal moment has value one at order zero. -/
theorem zeroth_azimuth : azimuthMoment 0 = 1 := by
  simp [GrazingLaunchHolonomy.azimuthMoment, Real.pi_ne_zero]

/-- Positive repaired lobes of all integer orders have mean second pitch
coefficient at least three quarters. -/
theorem repaired_order_floor (L : ℕ) (active : 0 < L) :
    (3 / 4 : ℝ) ≤ L * (2 * (L : ℝ) + 1) * azimuthMoment L / 2 := by
  induction L with
  | zero => omega
  | succ k ih =>
    have recur := moment_recurrence k
    by_cases hk : k = 0
    · subst k
      rw [zeroth_azimuth] at recur
      norm_num at recur ⊢
      linarith
    · have lower := ih (by omega)
      have pos := GrazingLaunchHolonomy.moment_pos k
      push_cast
      have step : ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1) + 1) * azimuthMoment (k + 1) / 2 -
          k * (2 * (k : ℝ) + 1) * azimuthMoment k / 2 =
          3 * (2 * (k : ℝ) + 1) * azimuthMoment k / 4 := by
        linear_combination (2 * (k : ℝ) + 3) / 4 * recur
      linarith [show 0 ≤ 3 * (2 * (k : ℝ) + 1) * azimuthMoment k / 4 by positivity]

/-- The floor is inherited by arbitrary positive mixtures with a measured
total active mass. -/
theorem repaired_mixture_floor {I : Type*} [MeasurableSpace I] (μ : Measure I)
    (w : I → ℝ) (L : I → ℕ) (mass : Integrable w μ) (nonneg : 0 ≤ᵐ[μ] w)
    (active : ∀ i, 0 < L i)
    (moment : Integrable (fun i => w i * (L i * (2 * (L i : ℝ) + 1) *
      azimuthMoment (L i) / 2)) μ) :
    (3 / 4 : ℝ) * (∫ i, w i ∂μ) ≤ ∫ i, w i * (L i * (2 * (L i : ℝ) + 1) *
      azimuthMoment (L i) / 2) ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae (mass.const_mul _) moment
  filter_upwards [nonneg] with i hi
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (repaired_order_floor _ (active i)) hi

/-- A compact jet family cannot fit an entire weakening sequence if the
paired limit excludes every convergent fitting subsequence. -/
theorem compact_sequence_exclusion {E : Type*} [MetricSpace E] {K : Set E}
    (compact : IsCompact K) (jets : ℕ → E) (within : ∀ n, jets n ∈ K)
    (fits : ℕ → Prop)
    (limitTest : ∀ j ∈ K, ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (jets ∘ φ) atTop (𝓝 j) → (∀ n, fits (φ n)) → False) :
    ¬ ∀ n, fits n := by
  intro accepted
  obtain ⟨j, hj, φ, strict, conv⟩ := compact.tendsto_subseq within
  exact limitTest j hj φ strict conv fun n => accepted (φ n)

end PlasmaLean.Design.PhasePairObstruction

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelStationaryRotation

/-! # Angular stationarity up to the inverse cube singularity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

open AngleTest

variable {ρ : Measure Space} {P M : ℝ} {w f : Space → ℝ}

/-- The derivative at the rotated momentum is the derivative along the
original rotation, evaluated at its new parameter. -/
theorem orbit_first (c : ContDiff ℝ 2 f) (i : Fin 3) (p : Space) (s : ℝ) :
    deriv (AngleTest.curve f i (AngleTest.orbit i p s)) 0 =
      deriv (AngleTest.curve f i p) s := by
  have e : AngleTest.curve f i (AngleTest.orbit i p s) =
      AngleTest.curve f i p ∘ (fun r => s + r) := by
    ext r
    simp [AngleTest.curve, orbit_add]
  rw [e]
  have d := ((AngleTest.smooth c i p).differentiable (by norm_num) s).hasDerivAt
  simpa using (d.comp_of_eq (0:ℝ) ((hasDerivAt_id' 0).const_add s)
    (by simp)).deriv

/-- Each second derivative along an axis integrates to zero. -/
theorem Spherical.axis_second [IsFiniteMeasure ρ] (sph : Spherical ρ)
    (supp : ∀ᵐ p ∂ρ, ‖p‖ ≤ P) (mw : Measurable w) (rad : IsRadialWeight w)
    {W : ℝ} (bw : ∀ x, ‖w x‖ ≤ W) (c : ContDiff ℝ 2 f) (i : Fin 3) :
    Integrable (fun p => w p * deriv (deriv (AngleTest.curve f i p)) 0) ρ ∧
      (∫ p, w p * deriv (deriv (AngleTest.curve f i p)) 0 ∂ρ) = 0 := by
  refine sph.generator supp mw rad bw
    (F := fun p => deriv (AngleTest.curve f i p) 0)
    ((joint_deriv (n := 1) (curve_smooth c i)).continuous.comp
      (continuous_id.prodMk continuous_const)) i
    (G := fun p => deriv (deriv (AngleTest.curve f i p))) (joint_second c i) ?_
  intro p s
  simp_rw [orbit_first c i p]
  exact (((AngleTest.smooth c i p).deriv' (n := 1)).differentiable (by simp) s).hasDerivAt

/-- Vanishing of the integrated angular Laplacian for bounded radial rates. -/
theorem Spherical.angular_bounded [IsFiniteMeasure ρ] (sph : Spherical ρ)
    (supp : ∀ᵐ p ∂ρ, ‖p‖ ≤ P) (mw : Measurable w) (rad : IsRadialWeight w)
    {W : ℝ} (bw : ∀ x, ‖w x‖ ≤ W) (c : ContDiff ℝ 2 f) :
    (∫ p, w p * lap f p ∂ρ) = 0 := by
  simp_rw [lap, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => (sph.axis_second supp mw rad bw c i).1)]
  exact Finset.sum_eq_zero fun i _ => (sph.axis_second supp mw rad bw c i).2

/-- Truncating the rate on invariant sets removes the boundedness condition. -/
theorem Spherical.angular [IsFiniteMeasure ρ] (sph : Spherical ρ)
    (supp : ∀ᵐ p ∂ρ, ‖p‖ ≤ P) (mw : Measurable w) (rad : IsRadialWeight w)
    (c : ContDiff ℝ 2 f) (ig : Integrable (fun p => w p * lap f p) ρ) :
    (∫ p, w p * lap f p ∂ρ) = 0 := by
  let s (n : ℕ) := {p | ‖w p‖ ≤ (n:ℝ)}
  have ms (n : ℕ) : MeasurableSet (s n) := measurableSet_le mw.norm measurable_const
  have mono : Monotone s := by
    intro i j h p hp
    exact (show ‖w p‖ ≤ (i:ℝ) from hp).trans (Nat.cast_le.mpr h)
  have all : (⋃ n, s n) = Set.univ :=
    eq_univ_of_forall fun p => mem_iUnion.mpr (exists_nat_ge ‖w p‖)
  have lim := tendsto_setIntegral_of_monotone ms mono (ig.integrableOn (s := ⋃ n, s n))
  have z (n : ℕ) : (∫ p in s n, w p * lap f p ∂ρ) = 0 := by
    have rw' : IsRadialWeight ((s n).indicator w) := by
      intro e p
      simp [s,Set.indicator,rad e]
    have bw (p) : ‖(s n).indicator w p‖ ≤ (n:ℝ) := by
      by_cases h : p ∈ s n
      · rw [indicator_of_mem h]
        exact h
      · simp [indicator_of_notMem h]
    rw [← integral_indicator (ms n)]
    change (∫ p, (s n).indicator (fun y => w y * lap f y) p ∂ρ) = 0
    simp_rw [indicator_mul_left]
    exact sph.angular_bounded supp (mw.indicator (ms n)) rw' bw c
  simp_rw [z, all, Measure.restrict_univ] at lim
  exact tendsto_nhds_unique lim tendsto_const_nhds

/-- Rotations fix the origin, so the value of the rate there does not affect
the test integral, even for measures with an atom at zero. -/
theorem lap_origin (c : ContDiff ℝ 2 f) : lap f 0 = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨_,_,b⟩ := linear_bound c i 1
  simpa using (b 0 (by simp) 0 (by simp))

/-- For finite spherical laws with finite inverse square moment, the singular
angular operator is integrable and has vanishing expectation. -/
theorem Spherical.angular_singular [IsFiniteMeasure ρ] (sph : Spherical ρ)
    (supp : ∀ᵐ p ∂ρ, ‖p‖ < P) (sq : Integrable (fun p => 1 / ‖p‖^2) ρ)
    (q : AngleTest.Rate P M w) (rad : IsRadialWeight w) (c : ContDiff ℝ 2 f) :
    Integrable (fun p => w p * lap f p) ρ ∧ (∫ p, w p * lap f p ∂ρ) = 0 := by
  obtain ⟨A,b⟩ := AngleTest.domination c q
  have ig : Integrable (fun p => w p * lap f p) ρ := by
    refine (sq.const_mul A).mono' (q.1.mul (lap_cont c).measurable).aestronglyMeasurable ?_
    filter_upwards [supp] with p hp
    by_cases h : p = 0
    · simp [h,lap_origin c]
    · rw [Real.norm_eq_abs, ← mul_div_assoc, mul_one]
      exact (b p (mem_ball_zero_iff.mpr hp) h).1
  exact ⟨ig, sph.angular (supp.mono fun _ hp => hp.le) q.1 rad c ig⟩

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

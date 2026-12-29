/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteMaxwellModel

/-! # Pulling spacetime vector tests through simultaneous dilations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace DiluteMaxwell

open Bath.Burn.Rel.Einstein Grey

open Fields.QSRank Discrepancy.Rays.Maxwell
open scoped Interval

variable {W : Set Space} {a Λ k u : ℝ} {A : ℝ × Space → Space}

def pull (a : ℝ) (A : ℝ × Space → Space) (p : ℝ × Space) :=
  A (a^2*p.1,span a • p.2)

namespace Probe
variable (p : Probe (vessel a Λ W) A) (ha : 0 < a)

include p ha

theorem scale : Probe (Dilation.back Λ ⁻¹' W) (pull a A) := by
  let h : ℝ × Space ≃ₜ ℝ × Space := (Homeomorph.smulOfNeZero (a^2) (by positivity)).prodCongr
    (Homeomorph.smulOfNeZero (span a) (span_pos ha).ne')
  refine ⟨p.reg.comp (f := fun z : ℝ × Space => (a^2*z.1,span a • z.2)) (by fun_prop),
    p.compact.comp_homeomorph h,?_⟩
  intro z hz
  exact (inside ha z.2).mp (p.support (h z) (tsupport_comp_subset_preimage A h.continuous hz))

theorem time (u : ℝ) (z : Space) :
    Actual.dt (pull a A) (u,z) = a^2 • Actual.dt A (a^2*u,span a • z) := by
  have v : HasDerivAt (fun t => a^2*t) (a^2) u := by
    simpa using (hasDerivAt_id' u).const_mul (a^2)
  exact (Actual.time_deriv (p.scale ha).reg u z).unique
    ((Actual.time_deriv p.reg (a^2*u) (span a • z)).scomp u v)

theorem face {F X : Field}
    (h : ∀ᵐ z, z ∈ Dilation.back Λ ⁻¹' W → X (a^2*u) (span a • z) = k • F u z) :
    (∫ z, ⟪X (a^2*u) z,A (a^2*u,z)⟫) =
      (span a)^3 * (k * ∫ z, ⟪F u z,pull a A (u,z)⟫) := by
  rw [dilation (span_pos ha)]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h] with z hz
  by_cases m : (u,z) ∈ tsupport (pull a A)
  · rw [hz ((p.scale ha).support _ m),real_inner_smul_left]
    rfl
  change ⟪_,pull a A (u,z)⟫ = _
  rw [(off (p.scale ha).reg m).1,inner_zero_right,inner_zero_right,mul_zero]

theorem response {F G J X Y R : Field}
    (h : ∀ᵐ z, z ∈ Dilation.back Λ ⁻¹' W →
      X (a^2*u) (span a • z) = k • F u z ∧
      Y (a^2*u) (span a • z) = (k*SI.light) • G u z ∧
      R (a^2*u) (span a • z) = (k/a^2) • J u z) :
    (∫ z, Actual.action A (a^2*u) z (X (a^2*u) z) (Y (a^2*u) z) (R (a^2*u) z)) =
      (span a)^3 * ((k/a^2) * ∫ z, Actual.action (pull a A) u z (F u z) (G u z) (J u z)) := by
  have curl (z : Space) : fieldCurl (fun y => pull a A (u,y)) z =
      span a • fieldCurl (fun y => A (a^2*u,y)) (span a • z) := by
    unfold fieldCurl
    rw [← CylAlgebra.curlOp_smul,← fderiv_comp_smul (f := fun y => A (a^2*u,y)) (span a)]
    rfl
  rw [dilation (span_pos ha)]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h] with z hz
  unfold Actual.action
  rw [p.time ha,curl]
  by_cases m : (a^2*u,span a • z) ∈ tsupport A
  · obtain ⟨j,l,r⟩ := hz ((inside ha z).mp (p.support _ m))
    rw [j,l,r,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_smul_right,real_inner_smul_right]
    simp only [pull]
    unfold span
    field_simp
  obtain ⟨j,l,r⟩ := off p.reg m
  simp [l,r,j,pull]

end Probe

theorem clock (_ha : 0 < a) (hu : 0 ≤ u) (f : ℝ → ℝ) :
    (∫ t in Ioc 0 (a^2*u), f t) = a^2 * ∫ t in Ioc 0 u, f (a^2*t) := by
  have e := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := u) f (a^2)
  rw [mul_zero,intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_of_le (mul_nonneg (sq_nonneg _) hu),smul_eq_mul] at e
  exact e.symm

end DiluteMaxwell
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

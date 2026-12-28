/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRestore

/-! # Every-interval weak equations in SI length and density units -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
open Fields MeasureTheory Set Filter Topology Metric Column Sample FieldData
open GraphMetric GraphMetric.Cuts GraphMetric.Cuts.PhaseMoment Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime V)
open scoped ENNReal ContDiff RealInnerProductSpace
def restoreForce (A : PhaseMoment.Field Space) : PhaseMoment.Field Space :=
  fun t x => A t (back x)

def restoreVelocity (V : Space → Space) := fun p => SI.light • V p

namespace Slot
variable (u : Slot) {W : Set Space} {a h : Space → ℝ}

theorem test_flux (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (ch : ContDiff ℝ ∞ h) (t : ℝ) :
    PhaseMoment.tested u.R (Cuts.transport (restore (10^20) u.f) (restoreVelocity u.V) h)
      (fderiv ℝ a) t =
    SI.light^3 * 10^20 * PhaseMoment.tested u.R (Cuts.transport u.f u.V h)
      (fderiv ℝ (spatialTest a)) t := by
  have r := (test_scale ca ka (subset_univ _)).2.2.2
  have d := ca.continuous_fderiv (by simp)
  have e : Cuts.transport (restore (10^20) u.f) (restoreVelocity u.V) h =
      restore (10^20 * SI.light) (Cuts.transport u.f u.V h) := by
    funext s x p
    simp only [Cuts.transport,restore,restoreVelocity,smul_eq_mul,smul_smul]
    congr 1
    ring
  rw [e,restore_test _ (u.flows ch) d (ka.fderiv ℝ)]
  have k : PhaseMoment.tested u.R (Cuts.transport u.f u.V h)
      (fderiv ℝ (spatialTest a)) t =
      SI.light * PhaseMoment.tested u.R (Cuts.transport u.f u.V h)
        (fun x => fderiv ℝ a (SI.light • x)) t := by
    unfold PhaseMoment.tested
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [r]
    rfl
  rw [k]
  ring

theorem restore_equation (ch : ContDiff ℝ ∞ h)
    (e : Equation (meterSet W) u.R (Cuts.part u.f h)
      (Cuts.forcing u.f u.S u.A u.Ω h) (Cuts.transport u.f u.V h)) :
    Equation W u.R (Cuts.part (restore (10^20) u.f) h)
      (Cuts.forcing (restore (10^20) u.f) (restore (10^20) u.S) (restoreForce u.A) u.Ω h)
      (Cuts.transport (restore (10^20) u.f) (restoreVelocity u.V) h) := by
  intro a ca ka wa s hs t ht
  obtain ⟨c,k,w,_⟩ := test_scale ca ka wa
  have ca' : Continuous (scalar a) := ca.continuous.smul continuous_const
  have ka' : HasCompactSupport (scalar a) := ka.smul_right
  have ep : Cuts.part (restore (10^20) u.f) h = restore (10^20) (Cuts.part u.f h) := by
    funext t x p
    simp only [Cuts.part,restore,smul_eq_mul]
    ring
  have eq : Cuts.forcing (restore (10^20) u.f) (restore (10^20) u.S)
      (restoreForce u.A) u.Ω h = restore (10^20) (Cuts.forcing u.f u.S u.A u.Ω h) := by
    funext t x p
    simp only [Cuts.forcing,restore,restoreForce,smul_eq_mul]
    ring
  simp_rw [ep,eq,restore_test _ (u.parts ch) ca' ka',restore_test _ (u.forces ch) ca' ka',
    u.test_flux ca ka ch,← mul_add]
  rw [← mul_sub,intervalIntegral.integral_const_mul]
  exact congrArg (fun b => SI.light^3 * 10^20 * b) (e _ c k w s hs t ht)

end Slot

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial

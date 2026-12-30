/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedContactEvent

/-! # Zero mass of grazing contacts from a linear occupation estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace Grazing
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

variable {f g : ℝ → Space} {v : Space}

/-- The time spent near a tangential contact dominates the thickness
by an arbitrarily large factor. A linear expected occupation bound
therefore rules out such contacts almost surely. -/
theorem event_null (p : Gross.Tree.Kinetic.Dynamics D y i P)
    (a : Along A) {K : ℝ}
    (h : ∀ᶠ δ in 𝓝[>] (0:ℝ), (∫⁻ z, dwell (thickening δ (frontier A)) z ∂P)
      ≤ ENNReal.ofReal (K*δ)) :
    P (event A) = 0 := by
  have b : Tendsto (fun ε : ℝ => ENNReal.ofReal (K*ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds (x:=K) |>.mul
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)))
  refine le_antisymm (ge_of_tendsto b ?_) zero_le
  filter_upwards [self_mem_nhdsWithin] with ε (e : 0 < ε)
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have pd (n : ℕ) : 0 < d n := by unfold d; positivity
  have l : Tendsto d atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall pd⟩
  have t : Tendsto (fun n => ε*d n) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero]
      using (tendsto_const_nhds (x:=ε)).mul (tendsto_nhdsWithin_iff.mp l).1,
      Eventually.of_forall fun n => mul_pos e (pd n)⟩
  let f := fun (n : ℕ) z =>
    dwell (thickening (ε*d n) (frontier A)) z * (ENNReal.ofReal (d n))⁻¹
  have q (n : ℕ) := ENNReal.ofReal_ne_zero_iff.mpr (pd n)
  apply SurfaceExit.event_bound (f:=f)
    (fun _ => (dwell_meas isOpen_thickening.measurableSet).mul measurable_const)
  · filter_upwards [p.motion] with z c m
    filter_upwards [l.eventually (dwell_lower a c m e)] with n j
    exact (ENNReal.mul_inv_cancel (q n) ENNReal.ofReal_ne_top).symm.trans_le
      (mul_le_mul_left j _)
  filter_upwards [t.eventually h] with n j
  unfold f
  rw [lintegral_mul_const _ (dwell_meas isOpen_thickening.measurableSet)]
  rw [← mul_assoc,ENNReal.ofReal_mul' (pd n).le] at j
  exact (mul_le_mul_left j _).trans_eq (ENNReal.mul_inv_cancel_right (q n) ENNReal.ofReal_ne_top)

end Grazing

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

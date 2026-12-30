/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBirthLaw

/-! # Momentum-integrated testing of the active, entry and termination measures -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier

open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic
namespace WallBirth
variable {a : Calibrated} {P : Parameters} {C L : ℝ} {u : Cell} {i : Fin 6}


variable {W D : Set Space} {s : SI.System W} {z : ℝ → Space → Cell}
    {T U : ℝ} {R : ℝ} {f : Species.Momentum → ℝ} {g : Space → ℝ}


variable {G : ℝ × Space → ℝ≥0∞}

theorem disintegrate (d : Cuts.Regular D) (s : SI.System W) (i : Fin 4) (T U : ℝ)
    {f : Gross.Tree.Kinetic.State → ℝ} (m : Measurable f) (h : Measurable G) :
    (∫⁻ z, G (z.1,z.2.1) ∂Gross.Tree.Kinetic.weight (Gross.Tree.Kinetic.box D s i T U) f) =
      ∫⁻ t in Ioc T U, ∫⁻ x in D,
        (∫⁻ p, ENNReal.ofReal (f (t,x,p)) ∂PhaseMoment.cap (s.u i).R) * G (t,x) := by
  let v := fun z : Gross.Tree.Kinetic.State => G (z.1,z.2.1)
  have b : Measurable v := h.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  let q := fun z => ENNReal.ofReal (f z)
  have j : Measurable q := m.ennreal_ofReal
  have a := phase_finite d s i
  rw [Gross.Tree.Kinetic.weight,lintegral_withDensity_eq_lintegral_mul _ j b,Gross.Tree.Kinetic.box,
    lintegral_prod _ (j.mul b).aemeasurable]
  apply lintegral_congr
  intro t
  have e : Measurable (fun z => (q*v) (t,z)) :=
    (j.mul b).comp (measurable_const.prodMk measurable_id)
  rw [Gross.Tree.phaseBox,lintegral_prod _ e.aemeasurable]
  apply lintegral_congr
  intro x
  have g : Measurable (fun p => q (t,x,p)) :=
    j.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  exact lintegral_mul_const (G (t,x)) g

theorem Balance.transfer (b : Balance s) (d : Cuts.Regular D) (T U : ℝ) (h : Measurable G) :
    (∫⁻ z, G (z.1,z.2.1) ∂Gross.Tree.Kinetic.weight (Gross.Tree.Kinetic.box D s 2 T U) (signed s 2)) =
    (∫⁻ z, G (z.1,z.2.1) ∂Gross.Tree.Kinetic.weight (Gross.Tree.Kinetic.box D s 2 T U) (-signed s 2)) := by
  rw [disintegrate d s 2 T U (signed_meas s 2) h,
    disintegrate d s 2 T U (signed_meas s 2).neg h]
  apply lintegral_congr
  intro t
  apply lintegral_congr
  intro x
  exact congrArg (· * G (t,x)) (b t x)

end WallBirth
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

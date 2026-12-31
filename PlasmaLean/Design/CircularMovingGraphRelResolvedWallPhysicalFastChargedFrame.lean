/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedPulseLaw

/-! # Full phase representatives and unfiltered local reactions at each time -/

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

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

variable {K : ℝ}

open Pulse.Every

/-- A single joint L¹ and L² representative of the actual cells,
including at the two endpoints. -/
theorem frame (r : Physical d L hi α K) (n : ∀ i, 0 ≤ α i) (p : s ∈ Icc (0:ℝ) 10) :
    ∃ X : Total, r.Frame s (⇑X) ∧ MemLp (⇑X) 2 Species.ν ∧ Truncated L X ∧
      ∀ᵐ z, atPoint X z = r.cells s z := by
  have ih := memLp_one_iff_integrable.mp (Every.env_lp b.P b.box (Λ * b.R + 10) L 1)
  obtain ⟨f,l⟩ := Every.slices (by norm_num : (0:ℝ) < 10) ih
    (Every.env_lp _ b.box _ _ 2) (r.time_test n)
    (r.weak_frames.mono (fun _ h => ⟨h.choose,h.choose_spec.1⟩)) p
  have i := l.int ih
  let X := i.toL1 f
  have e : ⇑X =ᵐ[Species.ν] f := i.coeFn_toL1
  have c : ∀ᵐ z, atPoint X z = r.cells s z := by
    filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top X,Measure.ae_ae_of_ae_prod e,
      r.identify p l] with z a j k
    exact Lp.ext ((a.trans j).trans k.symm)
  refine ⟨X,⟨(Lp.stronglyMeasurable X).measurable,?_,?_⟩,(r.frame_mem l).ae_eq e.symm,?_,c⟩
  · filter_upwards [l.bound,e] with z u h
    rwa [h]
  · intro φ d j
    rw [← l.test φ d j]
    exact integral_congr_ae (e.mul EventuallyEq.rfl)

  · have m : MeasurableSet {z : Species.Phase | z.2.2 ∉ closedBall (0:Space) L → X z = 0} := by
      simp only [imp_iff_or_not,not_not]
      exact (measurableSet_eq_fun (Lp.stronglyMeasurable X).measurable
        (measurable_const (a:=(0:ℝ)))).union
        ((measurableSet_closedBall (x:=(0:Space)) (ε:=L)).preimage (measurable_snd.comp measurable_snd))
    apply (Measure.ae_prod_iff_ae_ae m).mpr
    filter_upwards [c,RelFiber.curry_ae ENNReal.one_ne_top X] with z u w
    filter_upwards [w,r.traces.support s z] with y j k l
    change atPoint X z y = X (z,y) at j
    rw [← j,u]
    exact k l

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

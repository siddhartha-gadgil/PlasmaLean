/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastODE
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialMatch

/-! # Spatial regionalMasks preserve the local collision law -/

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

variable {A : Set Space}

def regionalMask (m : MeasurableSet A) : RelJump.Square →L[ℝ] RelJump.Square :=
  let U := onException A
  let e : MeasurableSet U := measurable_fst m
  let f := fun p : RelJump.Square => ((Lp.memLp p).indicator e.nullMeasurableSet).toLp _
  have h (p : RelJump.Square) : ⇑(f p) =ᵐ[Species.ν] U.indicator (⇑p) :=
    ((Lp.memLp p).indicator e.nullMeasurableSet).coeFn_toLp
  let T : RelJump.Square →ₗ[ℝ] RelJump.Square :=
    { toFun := f
      map_add' := by
        intro p q
        apply Lp.ext
        filter_upwards [h (p+q), h p,h q,Lp.coeFn_add (f p) (f q),Lp.coeFn_add p q]
          with z i j k l b
        rw [i,l,Pi.add_apply,j,k]
        by_cases a : z ∈ U
        · rw [indicator_of_mem a,indicator_of_mem a,indicator_of_mem a,b]; rfl
        simp [a]
      map_smul' := by
        intro r p
        apply Lp.ext
        filter_upwards [h (r • p),h p,Lp.coeFn_smul r (f p),Lp.coeFn_smul r p]
          with z i j k b
        change f (r • p) z = (r • f p) z
        rw [i, k, Pi.smul_apply, j]
        by_cases a : z ∈ U
        · rw [indicator_of_mem a,indicator_of_mem a,b]; rfl
        simp [a] }
  T.mkContinuous 1 fun p => by
    rw [one_mul,Lp.norm_def,Lp.norm_def]
    change (eLpNorm (⇑(f p)) 2 Species.ν).toReal ≤ _
    rw [eLpNorm_congr_ae (h p)]
    apply ENNReal.toReal_mono (Lp.memLp p).eLpNorm_ne_top
    apply eLpNorm_mono ((Lp.memLp p).indicator e.nullMeasurableSet).aestronglyMeasurable
    intro z
    by_cases a : z ∈ U <;> simp [a]

theorem regionalMask_ae (m : MeasurableSet A) {X : RelJump.Square} {f : Species.Phase → ℝ}
    (e : ⇑X =ᵐ[Species.ν] f) : ⇑(regionalMask m X) =ᵐ[Species.ν] (onException A).indicator f := by
  have k : MeasurableSet (onException A) := measurable_fst m
  refine (((Lp.memLp X).indicator k.nullMeasurableSet).coeFn_toLp).trans ?_
  filter_upwards [e] with z h
  by_cases a : z ∈ onException A
  · rw [indicator_of_mem a,indicator_of_mem a,h]
  rw [indicator_of_notMem a,indicator_of_notMem a]

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

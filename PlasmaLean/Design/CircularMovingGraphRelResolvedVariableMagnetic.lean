/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableForce

/-! # Recovery of all magnetic components from bounded SI acceleration probes -/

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

namespace Occupation.Variable
open Gross.Tree.Kinetic Orbit
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {ℓ a b₀ b₁ b₂ b₃ : ℝ}
    {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {P : Measure Book}
    {E : Set Book} {s : Gross.Tree.Kinetic.State}

variable {F : ℝ × Space → ℝ}

variable {U V : ℝ × Space → Space}

theorem axis (y : SI.System W) (i : Fin 4) (p : Space) (h : ‖p‖ = 1) :
    FieldCap (fun z => cross p (y.B z.1 z.2)) := by
  let R := (y.u i).R
  have r : 0 < R := (y.u i).pos
  have j : R • p ∈ closedBall 0 (y.u i).R := by
    rw [mem_closedBall_zero_iff,norm_smul,h,mul_one,Real.norm_of_nonneg r.le]
  have v := (probe y i (R • p) j).sub (electric y)
  let a := SI.light * ((Capped.shellEnergy (SI.rest i) (R • p))⁻¹ * R)
  have ap : 0 < a := by
    have := light_pos
    have := SI.rest_pos i
    unfold a Capped.shellEnergy
    positivity
  have q (b : Space) : cross (SI.speed i (R • p)) b = a • cross p b := by
    rw [SI.speed,Capped.speedField,smul_smul _ R,smul_smul,← crossBilinear_apply,map_smul]
    rfl
  simpa only [add_sub_cancel_left,q,inv_smul_smul₀ ap.ne'] using
    v.smul a⁻¹

def unit (j : Fin 3) : Space := EuclideanSpace.single j 1

theorem norm_unit (j : Fin 3) : ‖unit j‖ = 1 := by
  simp [unit,EuclideanSpace.single]

theorem resolve (b : Space) :
    (-1/2:ℝ) • (cross (unit 0) (cross (unit 0) b) +
      cross (unit 1) (cross (unit 1) b) + cross (unit 2) (cross (unit 2) b)) = b := by
  have c₀ (p q : Space) : cross p q 0 = p 1 * q 2 - p 2 * q 1 := rfl
  have c₁ (p q : Space) : cross p q 1 = p 2 * q 0 - p 0 * q 2 := rfl
  have c₂ (p q : Space) : cross p q 2 = p 0 * q 1 - p 1 * q 0 := rfl
  ext j
  fin_cases j <;> norm_num [unit,EuclideanSpace.single,c₀,c₁,c₂,Pi.single_apply] <;> ring

theorem magnetic (y : SI.System W) : FieldCap (fun z => y.B z.1 z.2) := by
  have j (k : Fin 3) := (axis y 0 (unit k) (norm_unit k)).rotate (unit k)
  simpa only [resolve] using (((j 0).add (j 1)).add (j 2)).smul (-1/2)

end Occupation.Variable

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

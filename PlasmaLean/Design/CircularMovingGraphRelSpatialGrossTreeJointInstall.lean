/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointEnclose

/-! # Install one observed equation on its matching kinetic slot -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open MaxwellGroup (forced)
open Rel.Average (V Spacetime)

variable {P : Parameters} {b : Calibrated} {M L R : ℝ} {W : Set Space}
    {w : ℝ → Space → Mild.Cell} {U : MaxwellGroup.State} {H : Space → Space}
    {J : ℝ → MaxwellGroup.State} {g : Fin 6 → Spacetime → Space → ℝ} {G : Total}
    {A : PhaseMoment.Field Space} {i : Fin 6} {α q : Fin 6 → ℝ}


/-- An observer can replace one species by another with the same rest
mass and charge but a different distribution and scattering rate. -/
theorem install (y : SI.System W) (u : Cuts.Capped W) (i : Fin 4) (κ : ℝ)
    (v : u.V = SI.speed i) (e : u.A = (y.u i).A)
    (s : ∀ h p, u.Ω h p = (κ/‖p‖^3) * Bath.AngleTest.lap h p) :
    ∃ z : SI.System W, z.E = y.E ∧ z.B = y.B ∧ z.u i = u ∧ z.ν i = fun r => κ/r^3 := by
  let z : SI.System W :=
    { u := fun j => if j = i then u else y.u j
      E := y.E
      B := y.B
      ν := fun j => if j = i then (fun r => κ/r^3) else y.ν j
      velocity := by
        intro j
        split
        · subst j; exact v
        · exact y.velocity _
      acceleration := by
        intro j t x p
        split
        · subst j; rw [e,y.acceleration]
        · exact y.acceleration ..
      scattering := by
        intro j h p
        by_cases l : j = i
        · subst j; simpa using s h p
        · simpa [l] using y.scattering j h p }
  exact ⟨z,rfl,rfl,by simp [z],by simp [z]⟩

/-- The fast alpha equation is fitted to the measured Maxwell field
without modifying momentum, time, or either field representative. -/
theorem Daughter.fast {y : SI.System W} {u : Cuts.Capped W} {κ : ℝ}
    (h : Daughter u b P w 4 (y.u 3).A κ) :
    ∃ z : SI.System W, z.E = y.E ∧ z.B = y.B ∧ z.u 3 = u ∧ z.ν 3 = fun r => κ/r^3 := by
  refine install y u 3 κ ?_ h.acceleration h.scattering
  rw [h.velocity]
  exact funext fun p => (si_speed 3 p).symm

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

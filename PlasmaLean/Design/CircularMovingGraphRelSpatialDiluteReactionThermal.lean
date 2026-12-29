/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionSlot

/-! # One electromagnetic field and the four thermal equations in physical units -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute


open Rel.Transfer Gross.Tree.Kinetic.Joint
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace ReactionLaw

variable {W : Set Space} {k a : ℝ} {u : Cuts.Capped W}
    {v : ℝ → Space → Cell} {i : Fin 6} {b : Calibrated}
    {P : Parameters} {A : PhaseMoment.Field Space} {s : SI.System W}

def acceleration (k : ℝ) (s : SI.System W) (i : Fin 4) : PhaseMoment.Field Space :=
  fun t x => SI.force (SI.charge i) i (field k s.E t x) (field k s.B t x)

theorem acceleration_eq (k : ℝ) (s : SI.System W) (i : Fin 4) :
    acceleration k s i = pull k k⁻¹ (s.u i).A := by
  funext t x z
  rw [acceleration,field,field,lorentz,pull,s.acceleration]

theorem thermal (q : 0 < k) (d : Model k b P s v) (j : Fin 4)
    (h : s.ν j = fun r => a/r^3) :
    Equation (region k W) k b P (distribution k v) j.castSucc.castSucc (acceleration k s j)
      (SI.speed j) (a/k) := by
  unfold Equation
  intro g B w c
  have f : Represents (s.u j).R g (pull k k⁻¹ (s.u j).f) := d.density j
  have S : Represents (s.u j).R B (pull k (k⁻¹^2) (s.u j).S) := d.source j
  have e : turn k (s.u j).Ω =
      fun w p => (a / k / ‖p‖^3) * Bath.AngleTest.lap w p := by
    funext w z
    rw [turn,s.scattering,h]
    ring
  have m := uncap (u:=s.u j) q c f S
  rw [← acceleration_eq,s.velocity,e] at m
  exact m

end ReactionLaw

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

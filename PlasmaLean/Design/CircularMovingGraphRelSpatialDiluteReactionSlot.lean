/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionUncap
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointFast

/-! # Physical clocks and local collision sources in the daughter equations -/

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

/-- SI transport of one of the six populations. The numerical density
unit in the local law is 10²⁰ particles per cubic metre. The test
integrals here use actual particles and the full momentum space. -/
def Equation (U : Set Space) (k : ℝ) (b : Calibrated) (P : Parameters)
    (f : ℝ → Space → Phase) (i : Fin 6) (A : PhaseMoment.Field Space)
    (V : Space → Space) (α : ℝ) :=
  let g := fun t x p => 10^20 * f t x (i,p)
  let B := fun t x p => 10^20 * law k b P (f t x) (i,p)
  ∀ h : Space → ℝ, ContDiff ℝ ∞ h →
    Full U (k*10) (Cuts.part g h)
      (Cuts.forcing g B A (fun w p => (α / ‖p‖^3) * Bath.AngleTest.lap w p) h)
      (Cuts.transport g V h)

theorem daughter (q : 0 < k) (d : Daughter u b P v i A a) :
    Equation (region k W) k b P (distribution k v) i (pull k k⁻¹ A)
      (restoreVelocity (Rel.Average.V (masses i))) (a/k) := by
  unfold Equation
  intro g B h c
  have f : Represents u.R g (pull k k⁻¹ u.f) := by
    intro t x
    have e := agrees (m:=k⁻¹) (d.phase (t/k) (back k x))
    simp only [g,distribution,population,Operation.restore,mul_left_comm (10^20:ℝ) k⁻¹]
    exact e
  have S : Represents u.R B (pull k (k⁻¹^2) u.S) := by
    intro t x
    have e := agrees (m:=k⁻¹^2) (d.source (t/k) (back k x))
    simp only [B,distribution,law_eq _ _ _ q,Operation.restore,mul_left_comm (10^20:ℝ) (k⁻¹^2)]
    exact e
  have e : turn k u.Ω =
      fun w p => (a / k / ‖p‖^3) * Bath.AngleTest.lap w p := by
    funext w z
    rw [turn,d.scattering]
    ring
  have m := uncap (u:=u) q c f S
  rw [d.acceleration,d.velocity,e] at m
  exact m

end ReactionLaw

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTimelineReset

/-! # The centered momentum and energy parts of the conversion jump -/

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

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


-- A conversion mark groups four histories with their Wiener drivers.
set_option synthInstance.maxSize 512


open Stochastic

namespace Timeline

variable {s : FourTracks D y b P w α} {q : Helium s} {t v : I} {j : Fin 3}


variable {E : Set Outcome} {f g : Outcome → ℝ}


theorem reset_momentum (a : Observed t E) (v : I) (j : Fin 3) :
    Centered q E (reset (fun x => x j) t v) := by
  let L : Space →L[ℝ] ℝ := EuclideanSpace.proj j
  refine reset_centered a v (L.integrable_comp (ash_integrable b).2) ?_
  have e := L.integral_comp_comm (ash_integrable b).2
  exact e.trans (by rw [show (∫ z, id z ∂b.ash.law) = 0 from ash_centered b,map_zero])

theorem reset_energy (a : Observed t E) (v : I) :
    Centered q E (reset (fun x => shellK Collision.A x - 22.5) t v) := by
  have k := (ash_integrable b).1
  exact reset_centered a v (k.sub (integrable_const 22.5))
    ((integral_sub k (integrable_const 22.5)).trans
      (by rw [ash_mean,integral_const,probReal_univ,one_smul,sub_self]))

open scoped Classical

/-- A physical jump on the common path. The time convention is to
read the incoming particle at equality and the outgoing one strictly
afterwards. -/
def jump (φ : Space → ℝ) (t v : I) : Outcome → ℝ :=
  onThermal fun z => if z.2.1 ∈ during t v then
    φ (Helium.after z) - φ (Helium.before z.2.1) else 0

def meanJump (φ : Space → ℝ) (m : ℝ) (t v : I) : Outcome → ℝ :=
  onThermal fun z => if z.2.1 ∈ during t v then m - φ (Helium.before z.2.1) else 0

theorem jump_sub (φ : Space → ℝ) (m : ℝ) (t v : I) (z : Outcome) :
    jump φ t v z - meanJump φ m t v z = reset (fun x => φ x - m) t v z := by
  cases z with
  | inl z => exact sub_zero 0
  | inr z =>
    by_cases h : z.2.1 ∈ during t v <;>
      simp [jump,meanJump,reset,onThermal,h]

theorem jump_energy (a : Observed t E) (v : I) :
    Centered q E (fun z => jump (shellK Collision.A) t v z -
      meanJump (shellK Collision.A) 22.5 t v z) :=
  (reset_energy a v).congr (ae_of_all _ fun z => (jump_sub _ _ _ _ z).symm)

end Timeline

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointFast

/-! # Weak Brownian histories in a measured momentum slot -/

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

variable {P : Parameters} {u : Mild.Cell} {M L : ℝ} {b : Calibrated}
    {D W : Set Space} {y : SI.System W} {i : Fin 4} {a : ℝ → Space → Mild.Cell}


/-- The kinetic realization theorem for a single slot. Its proof uses
neither a thermal classification nor information on the other slots. -/
theorem slot_sde (u : Enclosed D y i) {κ : ℝ} (b : 0 ≤ κ)
    (a : ∀ p : Space, y.ν i ‖p‖ = κ / ‖p‖^3) :
    ∃ X B, WeakSDE D y i X B := by
  obtain ⟨_,b₀⟩ := u.2 1
  obtain ⟨_,r⟩ := Gross.Tree.kinetic_balance u
  have n (q : Space) : 0 ≤ y.ν i ‖q‖ := by rw [a]; positivity
  obtain ⟨X,_,h⟩ := dense_ledger b₀.reg r n
  have m : Measurable (frequency y i) := by
    unfold frequency
    simp only [a]
    fun_prop
  obtain ⟨B,d⟩ := (h.tangential_driver b a).choose_spec.driven (h.represented r m n)
  exact ⟨X,B,d.weak_sde⟩

/-- Vanishing of this single species is enough to enclose its flow. -/
def Clear (u : Cuts.Capped W) (w : ℝ → Space → Mild.Cell) :=
  ∀ t x, w t (Spatial.back x) = 0 → ∀ᵐ p ∂PhaseMoment.cap u.R, u.f t x p = 0

theorem Clear.flow (e : Clear (y.u i) a) (h : Space → ℝ) {t : ℝ} {x : Space}
    (z : a t (Spatial.back x) = 0) : Gross.Windows.flow y i h t x = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [e t x z] with p hp
  simp [Cuts.transport,hp]

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

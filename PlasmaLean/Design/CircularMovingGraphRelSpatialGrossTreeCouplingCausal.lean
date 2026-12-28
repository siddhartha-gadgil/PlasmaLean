/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingTilt

/-! # Future light-cone support of both conditional phase measures -/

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

namespace Kinetic

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {P Q : Measure (State × State)}

/-- Light-cone support uses the laboratory time and SI position. -/
def causal (z : State × State) : Prop :=
  z.1.1 ≤ z.2.1 ∧ ‖z.2.2.1 - z.1.2.1‖ ≤ SI.light * (z.2.1 - z.1.1)

/-- Intersecting the affine score inequalities recovers exactly the
time orientation and the norm bound. -/
theorem causal_of_tilts {z : State × State} (e : ∀ v, tilt v z.2 ≤ tilt v z.1) : causal z := by
  let t := z.2.1 - z.1.1
  let x := z.2.2.1 - z.1.2.1
  have h (v : Space) : ⟪v,x⟫ ≤ (‖v‖ * SI.light + 1) * t := by
    unfold x t
    rw [inner_sub_right]
    have a := e v
    unfold tilt at a
    linarith only [a]
  have a : 0 ≤ t := by simpa using h 0
  refine ⟨sub_nonneg.mp a,?_⟩
  change ‖x‖ ≤ SI.light * t
  by_contra! b
  have k := mul_nonneg light_pos.le a
  have g : 0 < ‖x‖ * (‖x‖ - SI.light * t) :=
    mul_pos (k.trans_lt b) (sub_pos.mpr b)
  let n := t / (‖x‖ * (‖x‖ - SI.light * t)) + 1
  have m : 0 ≤ n := add_nonneg (div_nonneg a g.le) zero_le_one
  have u := h (n • x)
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg m] at u
  have q : t < n * (‖x‖ * (‖x‖ - SI.light * t)) :=
    (div_lt_iff₀ g).mp (lt_add_one _)
  linarith only [q,u]

variable (p : Transition.Slab (tests y i) (incoming D y i r s) (outgoing D y i r s)
  (occupied D y i r s) P Q)
include p

/-- Almost every pair satisfies each fixed affine score constraint. -/
theorem tilt_order (d : Regular D) (l : r ≤ s) (v : Space) :
    ∀ᵐ z ∂(P+Q), tilt v z.2 ≤ tilt v z.1 := by
  have c : Continuous (tilt v) := by unfold tilt; fun_prop
  apply score_order p d l c
  intro ρ h
  have b : ContDiff ℝ ∞ (growth ρ v) :=
    (contDiff_const.mul (innerSL ℝ v).contDiff).exp
  have a : ContDiff ℝ ∞ (decay ρ v) := (contDiff_const.mul contDiff_id).exp
  exact ⟨_,tensor_mem y i a b (ψ:=1) contDiff_const,tilt_value y i ρ v,
    tensor_int d y i a b contDiff_const r s,tilt_rate y i h v⟩

/-- Simultaneous future light-cone support holds for the start-end law
and for the start-occupation law, including particles born within the slab. -/
theorem causal_ae (d : Regular D) (l : r ≤ s) : ∀ᵐ z ∂(P+Q), causal z := by
  obtain ⟨S,b,c⟩ := TopologicalSpace.exists_countable_dense Space
  have := b.to_subtype
  have e : ∀ᵐ z ∂(P+Q), ∀ v : S, tilt v z.2 ≤ tilt v z.1 :=
    ae_all_iff.mpr (fun v => tilt_order p d l v)
  filter_upwards [e] with z h
  have k (x : State) : Continuous (fun v => tilt v x) := by unfold tilt; fun_prop
  apply causal_of_tilts
  exact fun v => closure_minimal (s:=S) (fun w g => h ⟨w,g⟩)
    (isClosed_le (k _) (k _)) (c v)

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

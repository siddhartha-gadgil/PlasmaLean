/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableAlgebra

/-! # Generator bounds for products with position factors -/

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
open Gross Gross.Tree Gross.Transition
namespace Maximal.Spatial
open Orbit.Magnetic
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t ε : ℝ}
variable {u v : Gross.Transition.Jet Gross.Tree.Kinetic.State} {r c : ℝ}
variable {g : Gross.Tree.Kinetic.State → ℝ} {φ ψ : Space → ℝ}

theorem product_drift (y : SI.System W) (i : Fin 4) (φ : Space → ℝ)
    (u : Gross.Transition.Jet Gross.Tree.Kinetic.State) :
    (Jet.product (frequency y i) (scalar i φ) u).2.1 =
      fun s => φ s.2.1 * u.2.1 s + u.1 s * fderiv ℝ φ s.2.1 (SI.speed i s.2.2) := by
  ext
  simp [Jet.product,scalar,Jet.bracket]

theorem regularity (d : Cuts.Regular D) (j : u ∈ wide y i) :
    Continuous u.1 ∧ Measurable u.2.1 ∧ Integrable u.2.1 (occupied D y i 0 10) := by
  induction j using Submodule.span_induction with
  | mem u h =>
    obtain ⟨φ,u,a,m,rfl⟩ := h
    obtain ⟨c,f,j⟩ := Maximal.regularity d m
    have l : Continuous (fun s : Gross.Tree.Kinetic.State => φ s.2.1) :=
      a.continuous.comp continuous_snd.fst
    have w : Continuous (fun s : Gross.Tree.Kinetic.State =>
        u.1 s * fderiv ℝ φ s.2.1 (SI.speed i s.2.2)) :=
      c.mul (((a.continuous_fderiv one_ne_zero).comp continuous_snd.fst).clm_apply
        ((SI.speed_smooth i).continuous.comp continuous_snd.snd))
    have := occupied_finite d y i 0 10
    rw [product_drift]
    exact ⟨l.mul c,(l.measurable.mul f).add w.measurable,(bounded_product d l j).add
      (compact_int (Kinetic.compact d y i 0 10) (occupied_inside d y i 0 10) w)⟩
  | zero => exact ⟨continuous_const,measurable_const,integrable_zero _ _ _⟩
  | add x y _ _ v w => exact ⟨v.1.add w.1,v.2.1.add w.2.1,v.2.2.add w.2.2⟩
  | smul c x _ v => exact ⟨continuous_const.smul v.1,measurable_const.smul v.2.1,
      v.2.2.smul c⟩



end Maximal.Spatial

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

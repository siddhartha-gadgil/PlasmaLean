/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableControl

/-! # Approximate the entire position-weighted algebra -/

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

theorem accurate (d : Cuts.Regular D) (h : u ∈ wide y i) : Approx D y i u := by
  induction h using Submodule.span_induction with
  | mem w h =>
    obtain ⟨φ,u,a,m,rfl⟩ := h
    exact scaled_approx d m a
  | zero =>
    refine ⟨0,le_rfl,0,integrable_zero _ _ _,fun _ _ => ⟨0,(tests y i).zero_mem,?_⟩⟩
    simp
  | add u v _ _ a b =>
    obtain ⟨C,p,F,j,t⟩ := a
    obtain ⟨D,q,G,k,z⟩ := b
    refine ⟨C+D,add_nonneg p q,F+G,j.add k,?_⟩
    intro ε e
    obtain ⟨w,f,l⟩ := t ε e
    obtain ⟨w',f',l'⟩ := z ε e
    refine ⟨_,(tests y i).add_mem f f',?_⟩
    intro s m
    obtain ⟨x,y⟩ := l s m
    obtain ⟨x',y'⟩ := l' s m
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_sub_add_comm,mul_add]
    exact ⟨(abs_add_le _ _).trans (add_le_add x x'),(abs_add_le _ _).trans (add_le_add y y')⟩
  | smul r u _ a =>
    obtain ⟨C,p,F,j,t⟩ := a
    refine ⟨|r| * C,mul_nonneg (abs_nonneg _) p,_,j.const_mul |r|,?_⟩
    intro ε e
    obtain ⟨w,f,l⟩ := t ε e
    refine ⟨_,(tests y i).smul_mem r f,?_⟩
    intro s m
    obtain ⟨x,y⟩ := l s m
    change |r*w.1 s-r*u.1 s| ≤ ε*(|r| * C) ∧ |r*w.2.1 s-r*u.2.1 s| ≤ ε*(|r| * F s)
    simp only [← mul_sub,abs_mul]
    exact ⟨(mul_le_mul_of_nonneg_left x (abs_nonneg r)).trans_eq (by ring),
      (mul_le_mul_of_nonneg_left y (abs_nonneg r)).trans_eq (by ring)⟩

end Maximal.Spatial

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

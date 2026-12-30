/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMaximalContact

/-! # Controlling polynomial antiderivatives at a fixed base point -/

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
namespace Maximal
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Gross.Tree Gross.Transition
variable {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {r c : ℝ}

variable {g : Gross.Tree.Kinetic.State → ℝ}

variable {ψ : ℝ → ℝ} {L ε : ℝ}
open Polynomial

theorem antiderivative (p : ℝ[X]) :
    ∃ q : ℝ[X], derivative q = p := by
  induction p using Polynomial.induction_on' with
  | add a b i j =>
    obtain ⟨y,g⟩ := i
    obtain ⟨z,h⟩ := j
    exact ⟨y+z,by rw [map_add,g,h]⟩
  | monomial n a =>
    refine ⟨monomial (n+1) (a/((n+1:ℕ):ℝ)),?_⟩
    rw [derivative_monomial,Nat.add_sub_cancel,div_mul_cancel₀ _ (by positivity)]

theorem primitive (p : ℝ[X]) (b : ℝ) :
    ∃ q : ℝ[X], derivative q = p ∧ q.eval 0 = b := by
  obtain ⟨q,h⟩ := antiderivative p
  exact ⟨q + C (b-q.eval 0),by simp [h],by simp⟩

theorem error_primitive (l : 0 < L) (e : 0 ≤ ε)
    (c : Differentiable ℝ ψ) {q : ℝ[X]} (b : q.eval 0 = ψ 0)
    (s : ∀ t ∈ Icc (-L) L, |(derivative q).eval t - deriv ψ t| ≤ ε/L)
    (x : ℝ) (h : x ∈ Icc (-L) L) :
    |q.eval x - ψ x| ≤ ε := by
  have a (t : ℝ) := (q.hasDerivAt t).sub (c t).hasDerivAt
  have z : (0:ℝ) ∈ Icc (-L) L := ⟨neg_nonpos.mpr l.le,l.le⟩
  have k := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (a t).hasDerivWithinAt)
    (fun t i => (Real.norm_eq_abs _).trans_le (s t i))
    (convex_Icc (-L) L) z h
  simp only [Pi.sub_apply,b,sub_self,sub_zero,Real.norm_eq_abs] at k
  exact k.trans ((mul_le_mul_of_nonneg_left (abs_le.mpr h)
    (div_nonneg e l.le)).trans_eq (div_mul_cancel₀ ε l.ne'))

end Maximal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

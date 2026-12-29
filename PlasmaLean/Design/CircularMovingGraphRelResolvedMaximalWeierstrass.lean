/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMaximalPrimitive

/-! # One-sided polynomial approximation with simultaneous second derivative control -/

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

theorem near (l : 1 ≤ L) (e : 0 < ε) (c : ContDiff ℝ 2 ψ) :
    ∃ q : ℝ[X], ∀ x ∈ Icc (-L) L, ψ x ≤ q.eval x ∧ q.eval x ≤ ψ x + 2*ε ∧
      |(derivative q).eval x - deriv ψ x| ≤ ε ∧
      |(derivative (derivative q)).eval x - deriv (deriv ψ) x| ≤ ε := by
  have p := zero_lt_one.trans_le l
  have j : ContDiff ℝ 1 (deriv ψ) := c.deriv'
  have w := j.continuous_deriv le_rfl
  obtain ⟨q,k⟩ := exists_polynomial_near_of_continuousOn (-L) L _ w.continuousOn
    (ε/L/L) (by positivity)
  obtain ⟨r,h,z⟩ := primitive q (deriv ψ 0)
  obtain ⟨s,m,n⟩ := primitive r (ψ 0)
  have a : ∀ x ∈ Icc (-L) L, |r.eval x - deriv ψ x| ≤ ε/L :=
    error_primitive p (by positivity) (j.differentiable one_ne_zero) z
      (fun t b => by rw [h]; exact (k t b).le)
  have b := error_primitive p e.le (c.differentiable (by norm_num)) n
    (fun t u => by rw [m]; exact a t u)
  have o := div_le_self e.le l
  refine ⟨s + C ε,?_⟩
  intro x f
  rw [eval_add,eval_C,map_add,derivative_C,add_zero,m,h]
  have g := abs_le.mp (b x f)
  exact ⟨by linarith only [g],by linarith only [g],(a x f).trans o,
    (k x f).le.trans ((div_le_self (by positivity) l).trans o)⟩

end Maximal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

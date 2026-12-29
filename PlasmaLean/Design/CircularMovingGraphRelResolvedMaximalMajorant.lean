/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMaximalGenerator

/-! # Positive-cost polynomial tests on the physical compact chamber -/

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

theorem excess {g b g' b' a w : ℝ}
    (e : 0 ≤ ε) (d : |g'-g| ≤ ε) (h : |b'-b| ≤ ε) :
    max (g'*a + b'*w) 0 ≤ max (g*a+b*w) 0 + ε*(|a|+|w|) := by
  have j : (g'-g)*a ≤ ε*|a| := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right d (abs_nonneg _)
  have k : (b'-b)*w ≤ ε*|w| := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  exact max_le (by linarith only [j,k,le_max_left (g*a+b*w) 0])
    (add_nonneg (le_max_right _ _) (by positivity))

theorem majorant (d : Cuts.Regular D) (a : u ∈ tests y i) (c : ContDiff ℝ 2 ψ) (e : 0 < ε) :
    ∃ w ∈ tests y i, ∀ s ∈ chamber D y i 0 10,
      ψ (u.1 s) ≤ w.1 s ∧ w.1 s ≤ ψ (u.1 s) + 2*ε ∧
      max (w.2.1 s) 0 ≤ max (chain y i u ψ s) 0 + ε * variation y i u s := by
  obtain ⟨R,b⟩ := (Gross.Tree.Kinetic.compact d y i 0 10).exists_bound_of_continuousOn
    (regularity d a).1.continuousOn
  obtain ⟨q,k⟩ := near (le_max_left 1 R) e c
  refine ⟨_,(Gross.Tree.Kinetic.closed y i).chain a q,?_⟩
  intro s h
  have l := (Real.norm_eq_abs _).symm.trans_le ((b s h).trans (le_max_right 1 R))
  obtain ⟨p,m,f,g⟩ := k _ (abs_le.mp l)
  exact ⟨p,m,excess e.le f g⟩

end Maximal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

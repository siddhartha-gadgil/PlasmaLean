/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathRigidity

/-! # Pathwise transport on every real interval and the full lifetime -/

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

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ} {z : Book} {v w : I}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- Drift identity at every pair of laboratory times simultaneously,
including lifetimes chosen as functions of the recorded history. -/
theorem deterministic (j : u ∈ tests y i)
    (l : ∀ x, Transition.Jet.bracket (frequency y i) u u x = 0) :
    ∀ᵐ z ∂P, IntegrableOn (fun t => u.2.1 (travel z t)) (lived z) ∧
      ∀ r ∈ I, ∀ s ∈ I, r ≤ s →
        u.1 (travel z s) - u.1 (travel z r) = along u.2.1 r s z := by
  have e := (p.regularity j).2
  filter_upwards [p.constant j l,(p.path_int e.1 e.2).1] with z k h
  refine ⟨h,?_⟩
  intro r v s w m
  have a := k r v
  have b := k s w
  unfold compensatedAt at a b
  rw [along_add h v.1 m] at b
  linarith only [a,b]

/-- On the lifetime itself the augmented clock equals laboratory time,
and the measure of integration is ordinary Lebesgue time. -/
theorem on_lifetime (j : u ∈ tests y i)
    (l : ∀ x, Transition.Jet.bracket (frequency y i) u u x = 0) :
    ∀ᵐ z ∂P, IntegrableOn (fun t => u.2.1 (t,(travel z t).2)) (lived z) ∧
      ∀ r s, (z first).1 ≤ r → r ≤ s → s ≤ (z last).1 →
        u.1 (travel z s) - u.1 (travel z r) =
          ∫ t in Ioc r s, u.2.1 (t,(travel z t).2) := by
  filter_upwards [p.deterministic j l,p.real_support,p.inside] with z h k v
  have a : (z first).1 ∈ I := (v first).1
  have b : (z last).1 ∈ I := (v last).1
  have e (t : ℝ) (q : t ∈ lived z) : u.2.1 (travel z t) = u.2.1 (t,(travel z t).2) := by
    have c := k.2.2 t ⟨a.1.trans q.1.le,q.2.trans b.2⟩
    rw [min_eq_left q.2,max_eq_right q.1.le] at c
    exact congrArg u.2.1 (Prod.ext c rfl)
  constructor
  · exact h.1.congr_fun e measurableSet_Ioc
  intro r s o m n
  have w : Ioc r s ⊆ lived z := Ioc_subset_Ioc o n
  rw [h.2 r ⟨a.1.trans o,m.trans (n.trans b.2)⟩ s ⟨a.1.trans (o.trans m),n.trans b.2⟩ m,
    along,inter_eq_left.mpr w]
  exact setIntegral_congr_fun measurableSet_Ioc (fun _ q => e _ (w q))

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

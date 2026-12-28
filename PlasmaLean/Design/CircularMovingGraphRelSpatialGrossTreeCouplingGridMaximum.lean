/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridHitting

/-! # A maximal kinetic inequality on the entire dense interval -/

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
variable {f g h k : State → State → ℝ}
variable {V : Set Book} {d : Stamp}
variable {γ : ℝ} {q : Marked → ℝ}

/-- Reaching the indicated variation at any observation in the interval. -/
def reached (f : State → State → ℝ) (γ : ℝ) (a b : Stamp) : Set Book :=
  {z | ∃ c ∈ Icc a b, γ ≤ f (z a) (z c)}

/-- Increasing finite sets exhaust the countably monitored interval. -/
theorem LaterMoment.maximum [IsFiniteMeasure P] (p : LaterMoment P Q f g)
    (m : Measurable (Function.uncurry f)) (e : ∀ x, f x x = 0)
    (r : ∀ x z, 0 ≤ f x z) (i : Integrable q Q) (n : 0 ≤ᵐ[Q] q)
    (w : ∀ᵐ z ∂Q, g (z.1 a) z.2 ≤ q z)
    (j : a ≤ b) (γ : ℝ) :
    P.real (reached f γ a b) * γ ≤ ∫ z in during (instant a) (instant b), q z ∂Q := by
  classical
  let cut (F : Finset Stamp) := F.filter (fun c => c ∈ Icc a b)
  let U (F : Finset Stamp) := (safe f γ a (cut F))ᶜ
  have l : Monotone U := by
    intro F G h z t k
    exact t (fun c u => k c ((Finset.filter_subset_filter _ h) u))
  have eq : reached f γ a b = ⋃ F, U F := by
    ext z
    simp only [reached,U,safe,cut,mem_ofPred_eq,mem_iUnion,mem_compl_iff,Finset.mem_filter]
    constructor
    · rintro ⟨c,v,t⟩
      exact ⟨{c},fun e => t.not_gt (e c ⟨Finset.mem_singleton_self _,v⟩)⟩
    rintro ⟨F,h⟩
    by_contra! u
    exact h (fun c v => u c v.2)
  have v := tendsto_measure_iUnion_atTop (μ:=P) l
  have t := ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp v).mul_const γ
  rw [eq]
  apply le_of_tendsto t
  exact Eventually.of_forall fun F => p.finite_hit m e r i n w j
    (F:=cut F) (fun _ v => (Finset.mem_filter.mp v).2) γ

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

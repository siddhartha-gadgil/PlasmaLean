/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridBarrier

/-! # A maximal inequality for every finite observation family -/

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

namespace LaterMoment
variable (p : LaterMoment P Q f g)
include p

variable [IsFiniteMeasure P]

/-- Condition successively on the event of no earlier breach. The
generator is charged once on each subinterval up to the end of the
observation period. -/
theorem finite_stop (m : Measurable (Function.uncurry f)) (e : ∀ x, f x x = 0)
    (i : Integrable q Q) (n : 0 ≤ᵐ[Q] q) (w : ∀ᵐ z ∂Q, g (z.1 a) z.2 ≤ q z)
    (j : a ≤ b) (k : ∀ c ∈ F, c ∈ Icc a b) (γ : ℝ) :
    (∫ z, stopped f γ a b F z ∂P) ≤ ∫ z in during (instant a) (instant b), q z ∂Q := by
  induction F using Finset.induction_on_max generalizing b with
  | empty =>
    have v := p.change le_rfl j MeasurableSet.univ i n w
    simpa [stopped,safe,e] using v
  | insert c F l ih =>
    obtain ⟨x,y⟩ := k c (Finset.mem_insert_self _ _)
    have h (t : Stamp) (u : t ∈ F) : t ∈ Icc a c :=
      ⟨(k t (Finset.mem_insert_of_mem u)).1,(l _ u).le⟩
    have r : MeasurableSet[observed c] (safe f γ a (insert c F)) := by
      apply safe_known m x
      intro t u
      exact (Finset.mem_insert.mp u).elim le_of_eq (fun v => (l t v).le)
    have t : MeasurableSet[observed c] (safe f γ a F) :=
      safe_known m x (fun t u => (l t u).le)
    rw [during_add i (instant_le.mpr x) (instant_le.mpr y)]
    exact (p.extend x y r (event_known t).1 i n w).trans (add_le_add (ih x h) le_rfl)

/-- Measure of first reaching the threshold at any of the selected
times, bounded without a factor for the number of tests. -/
theorem finite_hit (m : Measurable (Function.uncurry f)) (e : ∀ x, f x x = 0)
    (r : ∀ x z, 0 ≤ f x z) (i : Integrable q Q) (n : 0 ≤ᵐ[Q] q)
    (w : ∀ᵐ z ∂Q, g (z.1 a) z.2 ≤ q z)
    (j : a ≤ b) (k : ∀ c ∈ F, c ∈ Icc a b) (γ : ℝ) :
    P.real (safe f γ a F)ᶜ * γ ≤ ∫ z in during (instant a) (instant b), q z ∂Q := by
  have l := (event_known (safe_known (γ:=γ) m j (fun c u => (k c u).2))).1
  apply le_trans _ (p.finite_stop m e i n w j k γ)
  have d := (integrable_const (μ:=P) γ).indicator l.compl
  rw [← smul_eq_mul,← setIntegral_const,← integral_indicator l.compl]
  apply integral_mono d (p.stopped_int l b)
  intro z
  by_cases h : z ∈ safe f γ a F <;> simp [stopped,h,r]

end LaterMoment

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

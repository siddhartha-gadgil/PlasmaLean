/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoProjection

/-! # Stopped gains are continuous martingales -/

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
variable {u' : Transition.Jet State} {V : Set Book}
variable {f h X Y : Book → ℝ} {A B : Fin 3 → Marked → ℝ}
    {G : Fin 3 → State → ℝ} {a' : I}
variable {M : I → Book → ℝ} {s₀ t₀ : I}

theorem gain_martingale [IsFiniteMeasure P] (h : Martingale M available P)
    (k : ∀ v, MemLp (M v) 2 P) (d : PastWeight P s₀ f) (q : s₀ ≤ t₀) :
    Martingale (stoppedGain M f s₀ t₀) available P := by
  constructor
  · intro v
    rcases le_total s₀ v with l|l
    · exact (d.adapted.mono (available.mono l)).mul
        (((h.stronglyAdapted _).mono (available.mono (min_le_left v t₀))).sub
         ((h.stronglyAdapted _).mono (available.mono (min_le_left v s₀))))
    rw [stoppedGain,min_eq_left (l.trans q),min_eq_left l,sub_self,mul_zero]
    exact stronglyMeasurable_const
  intro v w l
  exact (condExp_congr_ae (project_gain h k d q w).symm).trans
    ((condExp_condExp_of_le (available.mono l) (available.le w)).trans
      (project_gain h k d q v))

theorem gain_continuous (a : ∀ᵐ z ∂P, Continuous (fun v => M v z)) (f : Book → ℝ)
    (s t : I) : ∀ᵐ z ∂P, Continuous (fun v => stoppedGain M f s t v z) := by
  filter_upwards [a] with z h
  have e (u : I) : Continuous (fun v : I => min v u) := continuous_id.min continuous_const
  exact continuous_const.mul ((h.comp (e t)).sub (h.comp (e s)))

theorem martingale_sum {α : Type*} (E : Finset α) (M : α → I → Book → ℝ)
    (h : ∀ i ∈ E, Martingale (M i) available P) :
    Martingale (∑ i ∈ E, M i) available P := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact martingale_zero ℝ available P
  | @insert a E b ih =>
    rw [Finset.sum_insert b]
    exact (h a (Finset.mem_insert_self ..)).add
      (ih fun i m => h i (Finset.mem_insert_of_mem m))

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

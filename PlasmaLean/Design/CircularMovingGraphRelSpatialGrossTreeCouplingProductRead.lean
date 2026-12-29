/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProductActivity

/-! # Bounded left-endpoint approximations of active physical coefficients -/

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
variable {κ : ℝ} {q : Space} {j k l : Fin 3} {x : State}

open Stochastic
variable {G : ℕ → State → ℝ} {g₀ : State → ℝ}

def liveRead (G : ℕ → State → ℝ) (n : ℕ) (v : I) (z : Book) : ℝ :=
  if (travel z v.val).1 = v.val then G n (travel z v.val) else 0

def stateRate (g : State → ℝ) := activeRate (fun z => g z.2)

theorem liveRead_meas (m : ∀ n, Measurable (G n)) (n : ℕ) (v : I) :
    StronglyMeasurable[available v] (liveRead G n v) := by
  have e : Measurable[available v] (fun z => travel z v.val) := (travel_adapted v).measurable
  exact (Measurable.ite (measurableSet_eq_fun e.fst measurable_const)
    ((m n).comp e) measurable_const).stronglyMeasurable

theorem liveRead_bound {C : ℝ} (a : 0 ≤ C) (b : ∀ n, ‖G n (travel z t)‖ ≤ C)
    (n : ℕ) (h : t ∈ I) : ‖liveRead G n ⟨t,h⟩ z‖ ≤ C := by
  unfold liveRead
  split
  · exact b n
  simpa using a

theorem Ledger.live_approximation (p : Ledger D y i univ P Q)
    (m : ∀ n, Measurable (G n))
    (b : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂P, ∀ t ∈ I, ∀ n, ‖G n (travel z t)‖ ≤ C)
    (d : ∀ᵐ z ∂P, ∀ t ∈ lived z, Tendsto (fun n => G n (travel z (leftEnd n t).val))
      atTop (𝓝 (g₀ (travel z t)))) :
    Approximation (labClock P) available (liveRead G) (stateRate g₀) := by
  obtain ⟨C,a,h⟩ := b
  constructor
  · intro n v
    exact ⟨liveRead_meas m n v,C,h.mono fun _ l => liveRead_bound a (l _ v.property) n _⟩
  · refine ⟨C,?_⟩
    filter_upwards [(labClock P).lift h] with z k n
    exact liveRead_bound a (k _ (leftEnd n z.2).property) n _
  filter_upwards [(labClock P).lift d,(labClock P).lift p.real_support,(labClock P).time]
    with z k l h
  have e := left_activity (z:=z.1) l.2.2 (t:=z.2) h
  by_cases j : z ∈ liveSet
  · have t := k z.2 j
    simp only [stateRate,activeRate,Set.indicator_of_mem j,Function.comp_apply,sampleMark]
    apply t.congr'
    filter_upwards [e] with n q
    exact (ite_eq_left (q.mpr j)).symm
  simp only [stateRate,activeRate,Set.indicator_of_notMem j]
  apply tendsto_const_nhds.congr'
  filter_upwards [e] with n q
  exact (ite_eq_right (mt q.mp j)).symm

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

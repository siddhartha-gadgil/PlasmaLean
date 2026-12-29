/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProductRegularize

/-! # Adaptive bounded approximations for the singular physical coefficients -/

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

theorem Ledger.live_continuous (p : Ledger D y i univ P Q)
    {f : State → ℝ} (m : Continuous f) :
    Approximation (labClock P) available (liveRead (fun _ => f)) (stateRate f) := by
  apply p.live_approximation (fun _ => m.measurable)
  · obtain ⟨C,h⟩ := (compact p.regular y i 0 10).exists_bound_of_continuousOn m.continuousOn
    refine ⟨|C|,abs_nonneg _,?_⟩
    filter_upwards [p.real_support] with z a t b n
    exact (h _ (a.1 _ b)).trans (le_abs_self _)
  filter_upwards [p.continuous_paths,p.inside] with z h e t d
  have v : t ∈ I := ⟨(e first).1.1.trans d.1.le,d.2.trans (e last).1.2⟩
  exact (m.tendsto _).comp (left_travel h.1 v)

theorem Ledger.live_clipped (p : Ledger D y i univ P Q) (κ : ℝ) (n : ℕ) (j l : Fin 3) :
    Approximation (labClock P) available
      (liveRead (fun _ x => clippedSigma κ n j l x.2.2)) (activeRate (boundedRow κ j n l)) :=
  p.live_continuous ((clipped_continuous κ n j l).comp continuous_snd.snd)

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

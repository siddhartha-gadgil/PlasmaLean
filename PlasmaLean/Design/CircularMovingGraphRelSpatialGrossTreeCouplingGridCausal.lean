/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridContinuous

/-! # Causality, spatial support and lifetimes on the entire real clock -/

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
variable {z : Book}

/-- Closedness under limits of the observation times as well as states. -/
theorem schedule_closed :
    IsClosed {q : (ℝ × ℝ) × (State × State) | feasible q.1.1 q.1.2 q.2.1 q.2.2} := by
  change IsClosed (({q : (ℝ × ℝ) × (State × State) | q.2.1.1 ≤ q.2.2.1} ∩
    {q | ‖q.2.2.2.1 - q.2.1.2.1‖ ≤ SI.light * (q.2.2.1 - q.2.1.1)}) ∩
    ({q | q.2.1 = q.2.2} ∪ (({q | q.1.1 ≤ q.2.1.1} ∩ {q | q.2.1.1 ≤ q.1.2}) ∩
      ({q | q.1.1 ≤ q.2.2.1} ∩ {q | q.2.2.1 ≤ q.1.2}))))
  repeat' first | apply IsClosed.inter | apply IsClosed.union | apply isClosed_le | apply isClosed_eq
  all_goals fun_prop

/-- Every real-time pair satisfies the same speed and freezing rule as
the rational phase observations. -/
theorem travel_ordered (h : UniformContinuous z)
    (m : ∀ a b : Stamp, a ≤ b → feasible (instant a) (instant b) (z a) (z b))
    (j : r ∈ I) (k : s ∈ I) (l : r ≤ s) : feasible r s (travel z r) (travel z s) := by
  rcases eq_or_lt_of_le l with e|e
  · rw [e]
    exact feasible_refl _ _
  have v := ((approach_time j).prodMk_nhds (approach_time k)).prodMk_nhds
    ((travel_limit h j).prodMk_nhds (travel_limit h k))
  apply schedule_closed.mem_of_tendsto v
  obtain ⟨x,l,u⟩ := exists_between e
  filter_upwards [(approach_time j).eventually_lt_const l,
    (approach_time k).eventually_const_lt u] with n q v
  exact m _ _ (instant_le.mp (q.trans v).le)

variable {w : Book → ℝ} {C : ℝ}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- Compact phase support, all causal constraints, and correct clipping
of the lifetime hold simultaneously at every real pulse time. -/
theorem real_support : ∀ᵐ z ∂P, (∀ t ∈ I, travel z t ∈ chamber D y i 0 10) ∧
    (∀ r ∈ I, ∀ s ∈ I, r ≤ s → feasible r s (travel z r) (travel z s)) ∧
    ∀ t ∈ I, (travel z t).1 = max (z first).1 (min t (z last).1) := by
  filter_upwards [p.uniform,p.inside,p.ordered,p.lifetimes] with z h k m j
  refine ⟨fun t v => (compact p.regular y i 0 10).isClosed.mem_of_tendsto
    (travel_limit h v) (Eventually.of_forall fun _ => k _),fun _ v _ w => travel_ordered h m v w,?_⟩
  intro t v
  apply tendsto_nhds_unique ((continuous_fst.tendsto _).comp (travel_limit h v))
  have u : Continuous (fun x : ℝ => max (z first).1 (min x (z last).1)) := by fun_prop
  exact ((u.tendsto t).comp (approach_time v)).congr' (Eventually.of_forall fun _ => (j _).symm)

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

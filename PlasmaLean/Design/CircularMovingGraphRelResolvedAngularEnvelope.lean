/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSupport

/-! # A common integrable envelope for the angular histories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {f g : Space → ℝ} {k : Mode} {θ : ℝ} {p : Space}

variable {a : Preparation} {c q R C K : ℝ} {Ω : Set Space}
  {x : Zone a c 1} {D : Data}
  (l : SpatialLaunch x q R C K Ω D)

local notation "Phase₀" => Flight.Species.Phase
local notation "m₀" => Flight.Species.ν


theorem phase_measurable {F : Phase₀ → ℝ}
    (h : ∀ i, Measurable (fun y : Space × Space => F (y.1,i,y.2))) : Measurable F := by
  have m : Measurable (fun z : Fin 6 × Space × Space => F (z.2.1,z.1,z.2.2)) :=
    measurable_from_prod_countable_right h
  exact m.comp (show Measurable (fun z : Phase₀ => (z.2.1,z.1,z.2.2)) by fun_prop)

theorem phase_continuous {F : Phase₀ → ℝ}
    (h : ∀ i, Continuous (fun y : Space × Space => F (y.1,i,y.2))) : Continuous F := by
  have m : Continuous (fun z : Fin 6 × Space × Space => F (z.2.1,z.1,z.2.2)) :=
    continuous_prod_of_discrete_left.mpr h
  exact m.comp (show Continuous (fun z : Phase₀ => (z.2.1,z.1,z.2.2)) by fun_prop)

def envelope (x : Zone a c 1) (q : ℝ) (D : Data) (z : Phase₀) :=
  ∑ k, |piece x q D k z.2.1 z.1 z.2.2|

theorem envelope_nonneg (x : Zone a c 1) (q : ℝ) (D : Data) (z : Phase₀) :
    0 ≤ envelope x q D z := Finset.sum_nonneg fun _ _ => abs_nonneg _

include l

theorem envelope_continuous : Continuous (envelope x q D) := by
  apply phase_continuous
  intro i
  exact continuous_finsetSum Finset.univ fun k _ => (piece_smooth l k i).continuous.abs

theorem envelope_compact : HasCompactSupport (envelope x q D) := by
  obtain ⟨A,_,s⟩ := piece_ball l
  refine HasCompactSupport.intro
    ((isCompact_closedBall (0:Space) A).prod ((isCompact_univ (X := Fin 6)).prod
      (isCompact_closedBall (0:Space) R))) ?_
  intro z h
  apply Finset.sum_eq_zero
  intro k _
  apply abs_eq_zero.mpr
  by_contra e
  exact h ⟨mem_closedBall_zero_iff.mpr (s k _ _ _ e).1,mem_univ _,
    mem_closedBall_zero_iff.mpr (s k _ _ _ e).2⟩

theorem envelope_memLp (p : ℝ≥0∞) : MemLp (envelope x q D) p m₀ :=
  (envelope_continuous l).memLp_of_hasCompactSupport (envelope_compact l)

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

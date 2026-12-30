/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularEnvelope

/-! # Bounded radial weights on decomposed launch profiles -/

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


/-- Phase density obtained by applying radial multipliers to the four pieces. -/
def weighted (x : Zone a c 1) (q : ℝ) (D : Data)
    (w : Mode → Fin 6 → ℝ → ℝ) (z : Phase₀) :=
  ∑ k, w k z.2.1 ‖z.2.2‖ * piece x q D k z.2.1 z.1 z.2.2

variable {w : Mode → Fin 6 → ℝ → ℝ}

theorem weighted_bound (x : Zone a c 1) (q : ℝ) (D : Data)
    (s : ∀ k i, ∀ r : ℝ, 0 ≤ r → |w k i r| ≤ 1) (z : Phase₀) :
    |weighted x q D w z| ≤ envelope x q D z := by
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (s k _ _ (norm_nonneg _))

theorem rate_measurable (k : Mode) {ν : ℝ → ℝ} (m : Measurable ν) (γ : ℝ) :
    Measurable (fun r => rate k (ν r) γ) := by
  cases k <;> simp only [rate,eigen,angularStep,angularFactor] <;> fun_prop

theorem exp_decay {t s : ℝ} (p : 0 ≤ s) (h : 0 ≤ t) : |Real.exp (-s*t)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p) h

include l

theorem weighted_measurable (m : ∀ k i, Measurable (w k i)) :
    Measurable (weighted x q D w) := by
  apply phase_measurable
  intro i
  apply Finset.measurable_fun_sum
  intro k _
  exact ((m k i).comp measurable_snd.norm).mul (piece_smooth l k i).continuous.measurable

theorem weighted_memLp (p : ℝ≥0∞) (m : ∀ k i, Measurable (w k i))
    (s : ∀ k i, ∀ r : ℝ, 0 ≤ r → |w k i r| ≤ 1) :
    MemLp (weighted x q D w) p m₀ := by
  refine (envelope_memLp l p).mono (weighted_measurable l m).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (envelope_nonneg ..)]
  exact weighted_bound x q D s z

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

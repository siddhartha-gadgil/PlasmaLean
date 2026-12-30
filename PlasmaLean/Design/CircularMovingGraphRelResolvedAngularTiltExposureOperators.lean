/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMask

/-! # A strongly acting current kernel and its exponential gap -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure


def gap (L : ℝ) := 2/(|L|+1)^3

theorem gap_pos (L : ℝ) : 0 < gap L := by unfold gap; positivity

theorem rate_mask (L : ℝ) (u : 0 ≤ s) :
    Mask (rateMask L s) (Real.exp (-gap L*s)) := by
  constructor
  · unfold rateMask
    apply Measurable.ite
    · exact ((measurableSet_eq_fun measurable_fst measurable_const).inter
        ((measurableSet_lt measurable_const measurable_snd.norm).inter
          (measurableSet_le measurable_snd.norm measurable_const)))
    all_goals fun_prop
  intro y
  unfold rateMask
  split
  next h =>
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    apply mul_le_mul_of_nonneg_right _ u
    apply neg_le_neg
    unfold gap
    have b := h.2.1
    gcongr
    exact h.2.2.trans ((le_abs_self L).trans (le_add_of_nonneg_right zero_le_one))
  rw [abs_zero]
  exact (Real.exp_pos _).le

theorem slow_mask : Mask slowMask 1 := by
  constructor
  · unfold slowMask
    exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      measurable_const measurable_const
  intro y
  unfold slowMask
  split <;> simp

def slow (q L : ℝ) := (current q L).comp slow_mask.transform

def fast (q L s : ℝ) := (current q L).comp
  (rate_mask L (le_max_left (0:ℝ) s)).transform

theorem slow_eq (q L : ℝ) (X : PhaseHilbert) :
    slow q L X = read q L slowMask X := slow_mask.read q L X

theorem fast_eq (q L : ℝ) (u : 0 ≤ s) (X : PhaseHilbert) :
    fast q L s X = read q L (rateMask L s) X := by
  refine ((rate_mask L (le_max_left (0:ℝ) s)).read q L X).trans ?_
  rw [max_eq_right u]

theorem fast_bound (q L : ℝ) (u : 0 ≤ s) :
    ‖fast q L s‖ ≤ ‖current q L‖ * Real.exp (-gap L*s) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro X
  refine ((current q L).le_opNorm _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine ((rate_mask L (le_max_left (0:ℝ) s)).bound X).trans_eq ?_
  rw [max_eq_right u]


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRates

/-! # Angular response maps for every limiting rate vector -/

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


namespace Rates
variable (a : Rates)
  {X Y : ℝ → Species.Phase → ℝ} {y T η γ R : ℝ} {Q : ℝ → ℝ}

def slowMask (z : Species.Momentum) :=
  if z.1 ∉ a.lost ∧ a.k z.1 = 0 then (1:ℝ) else 0

def rateMask (L s : ℝ) (z : Species.Momentum) :=
  if 0 < a.k z.1 ∧ 0 < ‖z.2‖ ∧ ‖z.2‖ ≤ L then
    Real.exp (-(2*a.k z.1/‖z.2‖^3)*s) else 0

def inverseMask (L : ℝ) (z : Species.Momentum) :=
  if 0 < a.k z.1 ∧ ‖z.2‖ ≤ L then ‖z.2‖^3/(2*a.k z.1) else 0

theorem slow_mask : Mask a.slowMask 1 := by
  constructor
  · exact ((measurable_of_finite (f:=fun i : Fin 6 =>
      if i ∉ a.lost ∧ a.k i = 0 then (1:ℝ) else 0)).comp measurable_fst)
  intro y
  unfold slowMask
  split <;> simp

theorem rate_mask (L : ℝ) (u : 0 ≤ s) : Mask (a.rateMask L s) 1 := by
  constructor
  · have j : Measurable (fun z : Species.Momentum => a.k z.1) :=
      (measurable_of_finite (f:=a.k)).comp measurable_fst
    unfold rateMask
    apply Measurable.ite
    · exact ((measurableSet_lt measurable_const j).inter
        ((measurableSet_lt measurable_const measurable_snd.norm).inter
          (measurableSet_le measurable_snd.norm measurable_const)))
    all_goals fun_prop
  intro y
  unfold rateMask
  split
  next h =>
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by have := a.pos y.1; positivity)) u
  simp

def slow (q L : ℝ) := (current q L).comp a.slow_mask.transform

def fast (q L s : ℝ) := (current q L).comp
  (a.rate_mask L (le_max_left (0:ℝ) s)).transform

def static (q L : ℝ) := read q L (a.inverseMask L)

theorem slow_eq (q L : ℝ) (X : PhaseHilbert) :
    a.slow q L X = read q L a.slowMask X := a.slow_mask.read q L X

theorem fast_eq (q L : ℝ) (u : 0 ≤ s) (X : PhaseHilbert) :
    a.fast q L s X = read q L (a.rateMask L s) X := by
  refine ((a.rate_mask L (le_max_left (0:ℝ) s)).read q L X).trans ?_
  rw [max_eq_right u]

end Rates


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

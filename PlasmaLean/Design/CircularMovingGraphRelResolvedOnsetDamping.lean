/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetQuartic
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSupport
public import PlasmaLean.Design.CircularMovingGraphRelBackgroundKernel

/-! # An integrable majorant for singular angular difference quotients -/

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
variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {k : Mode} {i : Fin 6}

/-- Right difference quotient of angular damping, extended at zero. -/
def decayRate (b t : ℝ) : ℝ :=
  if t = 0 then -b else t⁻¹ * (Real.exp (-b*t) - 1)

theorem decay_bound {b t : ℝ} (p : 0 ≤ b) (h : 0 ≤ t) : |decayRate b t| ≤ b := by
  unfold decayRate
  split
  · rw [abs_neg,abs_of_nonneg p]
  next m =>
    have u := h.lt_of_ne (Ne.symm m)
    have k := Real.add_one_le_exp (-b*t)
    have g := Real.exp_le_one_iff.mpr (show -b*t ≤ 0 from mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr p) h)
    rw [abs_mul,abs_of_pos (inv_pos.mpr u),abs_of_nonpos (sub_nonpos.mpr g),
      inv_mul_le_iff₀ u]
    linarith

theorem decay_limit (b : ℝ) :
    Tendsto (decayRate b) (𝓝[>] 0) (𝓝 (-b)) := by
  have a : HasDerivAt (fun t => Real.exp (-b*t)) (-b) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul (-b)).exp
  have h := (hasDerivAt_iff_tendsto_slope_zero.mp a).mono_left (nhdsGT_le_nhdsNE _)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [decayRate,(show 0 < t from ht).ne']

theorem inverse_bound {b A r f : ℝ} (pb : 0 ≤ b) (pr : 0 ≤ r)
    (m : |f| ≤ A*r) (h : 0 ≤ t) :
    |decayRate (b/r^3) t * f| ≤ b*A*(r^2)⁻¹ := by
  rw [abs_mul]
  refine (mul_le_mul (decay_bound (by positivity) h) m (abs_nonneg _) (by positivity)).trans_eq ?_
  by_cases z : r = 0
  · simp [z]
  field_simp

theorem integrable_inverse (R : ℝ) :
    Integrable (fun p : Species.Momentum =>
      RelBackground.part (|R|+1) p.2) Species.μ :=
  (RelBackground.part_int _).comp_snd Measure.count

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

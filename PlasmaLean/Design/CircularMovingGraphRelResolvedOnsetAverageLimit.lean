/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetAverage

/-! # Strong phase convergence controls the measured current -/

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

variable {f : Species.Phase → ℝ}

theorem phase_square (hf : MemLp f 2 Species.ν) :
    (∫ y, f y^2 ∂Species.ν) = (eLpNorm f 2 Species.ν).toReal^2 := by
  rw [← Lp.norm_toLp f hf,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with y e
  rw [real_inner_self_eq_norm_sq,e,Real.norm_eq_abs,sq_abs]

theorem toCurrent_bound (q L : ℝ) (f : Species.Phase → ℝ) :
    ‖toCurrent q L f‖^2 ≤ (eLpNorm f 2 Species.ν).toReal^2 * flowCost (charges q) L := by
  by_cases h : MemLp f 2 Species.ν
  · rw [norm_squared,← phase_square h]
    refine le_trans (le_of_eq ?_) (currentPart_bound q L h).2
    apply integral_congr_ae
    filter_upwards [toCurrent_eq q L h] with x j
    rw [j]
  simp only [toCurrent,dite_eq_right h,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow]
  exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

theorem moment_vanishes (q L : ℝ) {f : ℝ → Species.Phase → ℝ}
    (s : Tendsto (fun t => eLpNorm (f t) 2 Species.ν) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => toCurrent q L (f t)) (𝓝[>] 0) (𝓝 0) := by
  have u := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp s).pow 2
  have v := u.mul_const (flowCost (charges q) L)
  rw [ENNReal.toReal_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at v
  have w := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds v
    (f:=fun t => ‖toCurrent q L (f t)‖^2)
    (fun _ => sq_nonneg _) (fun _ => toCurrent_bound _ _ _)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using w.sqrt

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

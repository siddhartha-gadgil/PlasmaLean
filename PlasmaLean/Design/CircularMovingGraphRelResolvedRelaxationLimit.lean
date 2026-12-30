/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationRadial

/-! # Strong continuity of the relaxed currents, including the limit at infinite time -/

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


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

namespace Relaxation

def response (_l : SpatialLaunch Z q R G K Ω Y) (i : Fin 6) (t : ℝ) :=
  toCurrent q R (radial Z q Y i (lost t))

def share (_l : SpatialLaunch Z q R G K Ω Y) (i : Fin 6) :=
  toCurrent q R (radial Z q Y i (fun _ => 1))

theorem moment_zero {u : Filter ℝ} (q L : ℝ) {f : ℝ → Species.Phase → ℝ}
    (s : Tendsto (fun t => eLpNorm (f t) 2 Species.ν) u (𝓝 0)) :
    Tendsto (fun t => toCurrent q L (f t)) u (𝓝 0) := by
  have u := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp s).pow 2
  have v := u.mul_const (flowCost (charges q) L)
  rw [ENNReal.toReal_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at v
  have w := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds v
    (f:=fun t => ‖toCurrent q L (f t)‖^2)
    (fun _ => sq_nonneg _) (fun _ => toCurrent_bound _ _ _)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using w.sqrt


include l

theorem integral_limit (i : Fin 6) {u : Filter ℝ} [u.IsCountablyGenerated]
    {f : ℝ → ℝ} (m : Measurable f) (h : ∀ r : ℝ, 0 ≤ r → |f r| ≤ 1)
    (p : ∀ᶠ s : ℝ in u, 0 ≤ s)
    (j : ∀ r > (0:ℝ), Tendsto (fun s => lost s r) u (𝓝 (f r))) :
    Tendsto (response l i) u (𝓝 (toCurrent q R (radial Z q Y i f))) := by
  let X (s : ℝ) := radial Z q Y i (lost s)
  let G := radial Z q Y i f
  have g := radial_mem l i m h
  have v := envelope_memLp l 2
  have a : Tendsto (fun s => eLpNorm (X s - G) 2 Species.ν) u (𝓝 0) := by
    refine strong_zero (v.add v) ?_ ?_ ?_
    · exact p.mono fun s hs => ((lost_mem l i hs).sub g).aestronglyMeasurable
    · filter_upwards [p] with s hs
      exact Eventually.of_forall fun z => (abs_sub _ _).trans
        (add_le_add (dominates (fun _ h => lost_bound hs h) z) (dominates h z))
    filter_upwards [ae_polar] with z hz
    have q₀ := j ‖z.2.2‖ (norm_pos_iff.mpr hz)
    simpa only [X,G,radial,Pi.sub_apply,sub_self] using
      (((q₀.const_mul (unitRate i z.2.1)).mul_const
        (piece Z q Y .dipole z.2.1 z.1 z.2.2)).sub_const (G z))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have w := (moment_zero q R a).norm
  rw [norm_zero] at w
  apply w.congr'
  filter_upwards [p] with s hs
  rw [response,subtract q R (lost_mem l i hs) g,add_sub_cancel_left]

theorem continuous (i : Fin 6) : ContinuousOn (response l i) (Ici 0) := by
  intro s hs
  apply integral_limit l i (lost_meas s) (fun _ h => lost_bound hs h) self_mem_nhdsWithin
  intro r _
  exact (show Continuous (fun t => lost t r) by unfold lost; fun_prop).continuousWithinAt

theorem saturation (i : Fin 6) : Tendsto (response l i) atTop (𝓝 (share l i)) := by
  apply integral_limit l i measurable_const (fun _ _ => by simp) (eventually_ge_atTop _)
  intro r h
  have a := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (show -(2/r^3) < 0 from neg_neg_of_pos (by positivity)))
  simpa only [Function.comp_def,id_eq,lost,sub_zero] using a.const_sub (1:ℝ)

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailCross

/-! # Joint measurability and the time-dependent tritium convolution -/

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

variable {P H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {slow : P →L[ℝ] H} {fast : ℝ → P →L[ℝ] H} {G : ℝ → P} {X : P}
  {a A B : ℝ}
  {f : ℝ → H} {C : ℝ}

variable (h : Damped fast G X a A B)

include h

theorem Damped.apply_cont {ι : Type*} [TopologicalSpace ι] {Z : Set ι}
    {u : ι → ℝ} {v : ι → P} (p : ∀ x ∈ Z, 0 ≤ u x)
    (c : ContinuousOn u Z) (g : ContinuousOn v Z) :
    ContinuousOn (fun x => fast (u x) (v x)) Z := by
  intro x m
  have e := ((h.strong (v x)).comp c p) x m
  have a : Tendsto (fun y => fast (u y) (v y - v x)) (𝓝[Z] x) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have j := (tendsto_iff_norm_sub_tendsto_zero.mp (g x m)).const_mul A
    rw [mul_zero] at j
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ j
    filter_upwards [self_mem_nhdsWithin] with y v₀
    refine ((fast _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((h.bound _ (p y v₀)).trans ?_) (norm_nonneg _))
    exact mul_le_of_le_one_right h.kernel (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.pos.le) (p y v₀)))
  have b := a.add e
  simp only [Function.comp_apply,map_sub,sub_add_cancel,zero_add] at b
  exact b

theorem Damped.measurable (slow : P →L[ℝ] H) :
    StronglyMeasurable (correction slow fast G) := by
  let Z := {y : ℝ × ℝ | y.2 ∈ Ioc 0 y.1}
  let f (y : ℝ × ℝ) := slow (G (max 0 y.2)) +
    fast (max 0 (y.1-y.2)) (G (max 0 y.2))
  have m : MeasurableSet Z := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst)
  have g : ContinuousOn (fun y : ℝ × ℝ => G (max 0 y.2)) univ :=
    h.source.comp (continuous_const.max continuous_snd).continuousOn fun _ _ => le_max_left ..
  have c : ContinuousOn f univ := (slow.continuous.comp_continuousOn g).add
    (h.apply_cont (fun _ _ => le_max_left ..)
      (continuous_const.max (continuous_fst.sub continuous_snd)).continuousOn g)
  have e := (continuousOn_univ.mp c).stronglyMeasurable.indicator m
  have j := StronglyMeasurable.integral_prod_right' (ν:=volume) e
  convert j using 1
  funext t
  change _ = ∫ u, Z.indicator f (t,u)
  rw [correction,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with u
  by_cases b : u ∈ Ioc 0 t
  · rw [indicator_of_mem b,indicator_of_mem (show (t,u) ∈ Z from b)]
    simp only [f,max_eq_right b.1.le,max_eq_right (sub_nonneg.mpr b.2)]
  rw [indicator_of_notMem b,indicator_of_notMem (show (t,u) ∉ Z from b)]

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

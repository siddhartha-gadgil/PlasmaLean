/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedReadings

/-! # The continuous launch of every spatial cell -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c e M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x e M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial MeteredRun LocalEnergy

namespace BalancedPulse
variable (d : BalancedPulse b W S w Λ L F hi rate)

def origin (a : Space) : Cell := seedCell (d.profile.data.seed a)

theorem origin_ae (a : Space) :
    ⇑(d.origin a) =ᵐ[Species.μ] fun y => launch x e (J.state w Λ (S (w/Λ))) (a,y) := by
  exact (seedCell_ae (d.profile.data.seed a)).trans
    (Eventually.of_forall fun p => congrFun (d.profile.data.prepared a).profile p)

theorem origin_at_zero (g : d.evolution.Traced z) : d.origin =ᵐ[volume] z 0 := by
  filter_upwards [Every.launch_eq g,RelFiber.curry_ae ENNReal.one_ne_top d.profile.data.total,
    Measure.ae_ae_of_ae_prod d.profile.data.law] with a h k r
  rw [h]
  apply Lp.ext
  exact (d.origin_ae a).trans ((EventuallyEq.symm r).trans k.symm)

theorem origin_continuous : Continuous d.origin := by
  let U : Set Species.Momentum := univ ×ˢ closedBall (0:Space) b.Rₘ
  let f := launch x e (J.state w Λ (S (w/Λ)))
  have k : IsCompact U := isCompact_univ.prod (isCompact_closedBall _ _)
  have off (a : Space) (y : Species.Momentum) (j : y ∉ U) : f (a,y) = 0 :=
    by_contra fun h => j ⟨mem_univ _,mem_closedBall_zero_iff.mpr (d.initial.support (a,y) h).2⟩
  rw [continuous_iff_continuousAt]
  intro a
  have h : Continuous (fun x => ∫ y in U, ‖f (x,y) - f (a,y)‖ ∂Species.μ) := by
    apply continuous_parametric_integral_of_continuous _ k
    exact (d.profile.continuous.sub
      (d.profile.continuous.comp (continuous_const.prodMk continuous_snd))).norm
  have j (p : Space) : ‖d.origin p - d.origin a‖ =
      ∫ y in U, ‖f (p,y) - f (a,y)‖ ∂Species.μ := by
    rw [L1.norm_eq_integral_norm,← integral_indicator k.measurableSet]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (d.origin p) (d.origin a),d.origin_ae p,d.origin_ae a]
      with y l m n
    rw [l,Pi.sub_apply,m,n]
    by_cases s : y ∈ U
    · rw [indicator_of_mem s]
    rw [indicator_of_notMem s]
    change ‖f (p,y) - f (a,y)‖ = _
    rw [off p y s,off a y s,sub_zero,norm_zero]
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [j]
  have r := h.tendsto a
  simpa only [sub_self,norm_zero,integral_zero] using r

end BalancedPulse

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

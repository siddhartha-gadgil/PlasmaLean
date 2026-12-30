/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetPlaneCone

/-! # A uniform outward derivative inequality for the smoothed gas fraction -/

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

namespace Onset

open InnerProductSpace

variable {w : ℝ} {x z e : Space} {O : Set Space}


theorem plane_gradient (p : 0 < w) (o : IsOpen O) (b : Bornology.IsBounded O)
    (v : ∀ y ∈ O, w/2 ≤ ⟪x-y,e⟫) :
    ‖fderiv ℝ (fraction w O) x‖ ≤ -2 * (fderiv ℝ (fraction w O) x e) := by
  let μ := volume.restrict O
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using (b.measure_lt_top (μ:=volume))⟩
  have c := (contDiff_infty_iff_fderiv.mp (Mollifier.smooth w)).2.continuous
  have j := integrable_shift (μ:=μ) c ((Mollifier.compact p).fderiv ℝ) x
  have u := (derivative_average (μ:=μ) (Mollifier.smooth w) (Mollifier.compact p) x).fderiv
  rw [fraction,Mollifier.mass,u,ContinuousLinearMap.integral_apply j,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae j.norm
    ((j.apply_continuousLinearMap e).const_mul _) ?_)
  filter_upwards [ae_restrict_mem o.measurableSet] with y hy
  exact radial_cone p (v y hy)

theorem positive_near (p : 0 < w) (o : IsOpen O)
    (a : z ∈ closure O) (j : ‖x-z‖ < w) : 0 < fraction w O x := by
  let S := ball x w ∩ O
  have b : z ∈ ball x w := by rwa [mem_ball,dist_comm,dist_eq_norm]
  have s : S.Nonempty := (_root_.mem_closure_iff.mp a) (ball x w) isOpen_ball b
  refine (integral_pos_iff_support_of_nonneg
    (f:=fun y => Mollifier.density w (x-y)) (fun _ => Mollifier.nonneg p _)
    (shift p x).integrableOn).mpr ?_
  have k := (isOpen_ball.inter o).measure_pos volume s
  rw [Measure.restrict_apply' o.measurableSet]
  refine k.trans_le (measure_mono ?_)
  intro y hy
  refine ⟨(Mollifier.positive p ?_).ne',hy.2⟩
  rw [← dist_eq_norm,dist_comm]
  exact hy.1

theorem thin_cap {η : ℝ} (q : 0 < η) :
    ∃ s ∈ Ioc (0:ℝ) (1/2), Mollifier.upper * tail s < η := by
  have g : Continuous (fun s : ℝ => Mollifier.upper * expNegInvGlue (s*(2-s))) :=
    continuous_const.mul ((expNegInvGlue.contDiff (n:=1)).continuous.comp (by fun_prop))
  have d := g.continuousAt (x:=0)
  have u : Mollifier.upper * expNegInvGlue (0*(2-0)) < η := by
    rw [expNegInvGlue.zero_of_nonpos (by norm_num),mul_zero]
    exact q
  have t : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioc (0:ℝ) (1/2) := Ioc_mem_nhdsGT (by norm_num)
  obtain ⟨s,a,l⟩ := (t.and ((d.eventually (gt_mem_nhds u)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨s,a,?_⟩
  rw [← Mollifier.exponent (show s ∈ Ioc (0:ℝ) 1 from ⟨a.1,by linarith only [a.2]⟩)]
  exact l

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakCarried

/-! # An explicit free electric price for two corrected current sheets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace Sheet
open Stress
open scoped Classical

open MaxwellGroup
open MaxwellGroup.Kirchhoff Bath.Burn.Rel.Flight.Species

open ConeGeometry
open scoped ENNReal

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    {v : TraceVacuum l j A B D E} {H : Space → Space}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V G W : Set Space}
    {μ p₁ p₂ β C : ℝ}

variable {U₀ V₀ S : ℝ}

open Stability.Peak


def electricCost (U₀ V₀ : ℝ) := sheetCost U₀ * V₀ + sheetCost U₀ * V₀

theorem electricCost_nonneg (a : 0 ≤ U₀) (b : 0 ≤ V₀) : 0 ≤ electricCost U₀ V₀ := by
  unfold electricCost sheetCost
  positivity

theorem launch_work (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C)
    (h : Jump v H i o Ψ U₀) (p : 0 < S) (pv : 0 ≤ V₀)
    (m : UniformM7 (torusMap v.R v.z) S V₀)
    (n : UniformM7 (torusMap v.S v.w) S V₀) :
    LaunchWork v H S (electricCost U₀ V₀) := by
  obtain ⟨J,N,a,j₀,b₀⟩ := wall_carried u h
  have j := ae_of_all cellMeasure j₀
  have b := ae_of_all cellMeasure b₀
  have f : ContDiff ℝ 2 (torusMap v.R v.z) := by
    rw [← u.first]
    exact (u.reg.point_smooth i).of_le (by norm_num)
  have g : ContDiff ℝ 2 (torusMap v.S v.w) := by
    rw [← u.last]
    exact (u.reg.point_smooth o).of_le (by norm_num)
  have c₁ := cone_bound_uniform f m
  have c₂ := cone_bound_uniform g n
  have pm : 0 ≤ sheetCost U₀ := by
    have := h.nonneg
    unfold sheetCost
    positivity
  filter_upwards [c₁,c₂,eventually_gt_atTop 0] with L hi ho pl
  intro _ _ _ _ _ _ _ _ _ _ U init k rad hk _ t ht y
  have c : Continuous (fun t => ‖readE (k.observe (free t U) y)‖) :=
    (readE.continuous.comp (k.observe_joint.comp (continuous_const.prodMk (free_cont U)))).norm
  apply all_time c p _ ht
  let w (x : Space) := ENNReal.ofReal (k.f (x-y))
  have d : Measurable w := (k.smooth.continuous.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  filter_upwards [hi w d (unit_mass hk y),ho w d (unit_mass hk y),
    ae_restrict_mem measurableSet_Ioc] with s x z hs
  have v := (a.scale pl).observe_cost init.2.2.1 (contDiff_const.smul f) (contDiff_const.smul g)
    j b hk y s hs.1.le
  apply (ENNReal.ofReal_le_ofReal_iff (electricCost_nonneg (U₀:=U₀) h.nonneg pv)).mp
  unfold electricCost
  rw [ofReal_norm_eq_eNorm,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul pm]
  refine v.trans ?_
  rw [mul_add,mul_left_comm (ENNReal.ofReal s) (ENNReal.ofReal (sheetCost U₀)),
    mul_left_comm (ENNReal.ofReal s) (ENNReal.ofReal (sheetCost U₀))]
  exact add_le_add (mul_le_mul_right z _) (mul_le_mul_right x _)

end Sheet
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

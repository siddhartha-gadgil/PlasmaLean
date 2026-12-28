/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionLongitude

/-! # A linked-current lower bound for the actual incident winding field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Metric Real
open scoped Interval RealInnerProductSpace ContDiff
open Vacuum Stress Forms PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
namespace Conduction

variable {R Z : ℝ → ℝ → ℝ} {H Y : Space → Space} {Ω : Set Space}
    {f : Space → ℝ}

private theorem poloidal_incident (e : EmbeddedTorus R Z)
    (vac : VacuumField Ω H) (mem : ∀ q, torusMap R Z q ∈ Ω)
    (cf : ContDiff ℝ 1 f) (grad : ∀ q u, fderiv ℝ f (torusMap R Z q) u =
      ⟪Y (torusMap R Z q),u⟫)
    (zero : ZeroPeriod (torusMap R Z) (H+Y)) :
    poloidalPeriod H R Z 0 = 0 := by
  let X := torusMap R Z
  let g := fun s : ℝ => f (X (s,0))
  have cx : ContDiff ℝ 2 X := e.toPeriodicC2Torus.contDiff_torusMap
  have cg : ContDiff ℝ 1 g := cf.comp ((cx.of_le (by norm_num)).comp
    (contDiff_id.prodMk contDiff_const))
  have eind : (∫ s in (0:ℝ)..2*π, deriv g s) = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun s _ => cg.differentiable one_ne_zero s)
      ((cg.continuous_deriv le_rfl).intervalIntegrable _ _)]
    exact sub_eq_zero.mpr (congrArg f (by simpa using e.periodicTorus.torusMap_add_θ (0,0)))
  have ch : Continuous (H ∘ X) := continuous_iff_continuousAt.mpr
    fun p => (vac.analyticOnNhd _ (mem p)).continuousAt.comp cx.continuous.continuousAt
  let k := fun s : ℝ => torusForm H R Z (s,0) (1,0)
  have ck : Continuous k := (ch.comp (continuous_id.prodMk continuous_const)).inner
    (((cx.continuous_fderiv (by norm_num)).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const)
  have sum : (∫ s in (0:ℝ)..2*π, k s + deriv g s) = 0 := by
    refine Eq.trans ?_ (zero 0)
    apply intervalIntegral.integral_congr
    intro s _
    have d : HasDerivAt (fun t => (t,(0:ℝ))) (1,0) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s 0)
    have a := (cx.differentiable (by norm_num) (s,0)).hasFDerivAt.comp_hasDerivAt s d
    have b := (cf.differentiable one_ne_zero (X (s,0))).hasFDerivAt.comp_hasDerivAt s a
    change k s + deriv (f ∘ (X ∘ fun t : ℝ => (t,0))) s = _
    rw [b.deriv]
    simp only [X,Pi.add_apply,inner_add_left,grad]
    rfl
  rw [intervalIntegral.integral_add (ck.intervalIntegrable _ _)
    ((cg.continuous_deriv le_rfl).intervalIntegrable _ _),eind,add_zero] at sum
  exact sum

/-- At some point on the torus, radius times *total* field magnitude is
bounded by the winding's longitudinal circulation per radian. Only the
incident field enters the circulation because the correction is exact. -/
theorem linked_lower (e : EmbeddedTorus R Z)
    (vac : VacuumField Ω H) (mem : ∀ q, torusMap R Z q ∈ Ω)
    (cf : ContDiff ℝ 1 f) (grad : ∀ q u, fderiv ℝ f (torusMap R Z q) u =
      ⟪Y (torusMap R Z q),u⟫)
    (zero : ZeroPeriod (torusMap R Z) (H+Y))
    (tan : ∀ q, ∃ u, fderiv ℝ (torusMap R Z) q u = (H+Y) (torusMap R Z q)) :
    ∃ q : AnglePoint, |R q.1 q.2| * ‖(H+Y) (torusMap R Z q)‖ ≤
      |toroidalPeriod H R Z 0 / (2*π)| := by
  have p := poloidal_incident e vac mem cf grad zero
  obtain ⟨g,px,pt,dg⟩ :=
    e.toPeriodicC2Torus.exists_periodic_potential_of_curl_eq_zero vac.isOpen
      (vac.contDiffOn.of_le (by norm_num)) vac.curl_eq_zero mem 0 0
  simp only [p,zero_div,zero_smul,sub_zero] at dg
  let X := torusMap R Z
  have cx : ContDiff ℝ 2 X := e.toPeriodicC2Torus.contDiff_torusMap
  have cg : Continuous g := continuous_iff_continuousAt.mpr (fun q => (dg q).continuousAt)
  refine longitude_at_critical e tan (f:=g + f ∘ X) (cg.add (cf.continuous.comp cx.continuous))
    (fun q => ?_) (fun q => ?_) ?_
  · simp only [Pi.add_apply,Function.comp_apply,X,px,e.periodicTorus.torusMap_add_θ]
  · simp only [Pi.add_apply,Function.comp_apply,X,pt,e.periodicTorus.torusMap_add_φ]
  intro q u
  have d := (cf.differentiable one_ne_zero (X q)).hasFDerivAt.comp q
    (cx.differentiable (by norm_num) q).hasFDerivAt
  rw [((dg q).add d).fderiv,Pi.add_apply,inner_add_left,add_apply,sub_apply,
    ContinuousLinearMap.comp_apply,grad,smul_apply,smul_eq_mul]
  change torusForm H R Z q u + _ = torusForm H R Z q u -
    toroidalPeriod H R Z 0 / (2*π) * u.2 + _ + _
  ring


end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

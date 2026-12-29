/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditCircleCapDerivative
public import PlasmaLean.Design.CircularMovingGraphAuditCircleCapEdge

/-! # Exact circulation of the canonical external link -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
open Set Filter Topology Fields MeasureTheory Real
open Forms Vacuum PhaseData CoilControl CoilControl.SmoothBoundary
open scoped RealInnerProductSpace ContDiff

namespace Cap
open intervalIntegral

private theorem cancel {θ : ℝ} (h : θ ∈ Icc 0 π) :
    (∫ t in (0:ℝ)..2*π, kernel θ t) = ∫ t in (0:ℝ)..2*π, dp θ t := by
  have cont : Continuous (dp θ) := continuous_iff_continuousAt.mpr fun t =>
    (continuousAt_dp h t).comp (f := fun a => (θ,a)) (continuousAt_const.prodMk_nhds continuousAt_id)
  have ck : Continuous (kernel θ) :=
    kernel_continuous.comp (f := fun t => (θ,t)) (by fun_prop)
  have cd : Continuous (dq θ) := by
    rw [show dq θ = dp θ - kernel θ from funext fun t => by
      rw [Pi.sub_apply,← identity h t,sub_sub_cancel]]
    exact cont.sub ck
  have eq : kernel θ = fun t => dp θ t - dq θ t := funext fun t => (identity h t).symm
  rw [eq,intervalIntegral.integral_sub (cont.intervalIntegrable _ _) (cd.intervalIntegrable _ _),
    integral_eq_sub_of_hasDerivAt (f := q θ) (fun t _ => second h t)
      (cd.intervalIntegrable _ _)]
  simp [q]

private theorem half : (∫ θ in (0:ℝ)..π, ∫ t in (0:ℝ)..2*π, kernel θ t) = -(2*π) := by
  have swap : (∫ θ in (0:ℝ)..π, ∫ t in (0:ℝ)..2*π, dp θ t) =
      ∫ t in (0:ℝ)..2*π, ∫ θ in (0:ℝ)..π, dp θ t := by
    simp only [intervalIntegral.integral_of_le pi_pos.le,
      intervalIntegral.integral_of_le two_pi_pos.le]
    apply integral_integral_swap
    rw [Measure.prod_restrict]
    have h : ContinuousOn (Function.uncurry dp) (Icc 0 π ×ˢ Icc 0 (2*π)) :=
      fun p hp => (continuousAt_dp hp.1 p.2).continuousWithinAt
    exact (h.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [intervalIntegral.integral_congr (g := fun θ => ∫ t in (0:ℝ)..2*π, dp θ t)
    (fun _ h => cancel (by rwa [uIcc_of_le pi_pos.le] at h)),swap,← edge]
  apply intervalIntegral.integral_congr
  intro t _
  apply integral_eq_sub_of_hasDerivAt (f := fun θ => p θ t)
  · intro θ h
    exact first (by rwa [uIcc_of_le pi_pos.le] at h) t
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le pi_pos.le]
    intro θ h
    exact ((continuousAt_dp h t).comp (f := fun a => (a,t))
      (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt

theorem sphere : (∫ θ in (0:ℝ)..2*π, ∫ t in (0:ℝ)..2*π, kernel θ t) = -(4*π) := by
  let f := fun θ => ∫ t in (0:ℝ)..2*π, kernel θ t
  have cf : Continuous f := continuous_parametric_intervalIntegral_of_continuous'
    kernel_continuous _ _
  have e : (fun θ => f (2*π-θ)) = f := by
    ext θ
    simp [f,kernel,factor,Real.cos_two_pi_sub]
  have q := integral_comp_sub_left (a := 0) (b := π) f (2*π)
  rw [e,show 2*π-π = π by ring,sub_zero] at q
  change (∫ θ in (0:ℝ)..2*π, f θ) = _
  rw [← integral_add_adjacent_intervals (cf.intervalIntegrable 0 π) (cf.intervalIntegrable π (2*π)),
    ← q,show (∫ θ in (0:ℝ)..π, f θ) = -(2*π) from half]
  ring

end Cap

/-- With t increasing, the linking circle has negative longitude period.
Reversing the current produces positive period μ. -/
theorem signed_link (μ I : ℝ) : axisPeriod (linkField μ I) = -(μ * I) := by
  rw [link_axis,Cap.sphere]
  have h := Real.pi_pos
  field_simp

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit

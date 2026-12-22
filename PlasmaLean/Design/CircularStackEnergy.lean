/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackSmoothDipole
public import PlasmaLean.Design.CircularStressWeak

/-! # Vanishing of the matched harmonic extension by truncated energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow



namespace SmoothBoundary

open Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical

def trim (ε t : ℝ) := ∫ s in (0:ℝ)..t, max (|s|-ε) 0

theorem trim_deriv (ε t : ℝ) : HasDerivAt (trim ε) (max (|t|-ε) 0) t := by
  have h : Continuous (fun s : ℝ => max (|s|-ε) 0) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem trim_reg (ε : ℝ) : ContDiff ℝ 1 (trim ε) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (trim_deriv ε x).differentiableAt,?_⟩
  rw [show deriv (trim ε) = fun t => max (|t|-ε) 0 from funext fun t => (trim_deriv ε t).deriv]
  fun_prop

theorem trim_zero {ε t : ℝ} (h : |t| ≤ ε) : trim ε t = 0 := by
  have p := (abs_nonneg t).trans h
  have e : EqOn (fun s : ℝ => max (|s|-ε) 0) (fun _ => 0) (uIcc 0 t) := by
    intro s hs
    have a : s ∈ Icc (-ε) ε := uIcc_subset_Icc ⟨neg_nonpos.mpr p,p⟩ (abs_le.mp h) hs
    exact max_eq_right (sub_nonpos.mpr (abs_le.mpr a))
  rw [trim,intervalIntegral.integral_congr e]
  simp

theorem trim_support {ε : ℝ} (pe : 0 < ε) {u : Space → ℝ}
    (dec : Tendsto u (cocompact Space) (𝓝 0)) : HasCompactSupport (trim ε ∘ u) := by
  rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact]
  filter_upwards [dec (Metric.ball_mem_nhds (0:ℝ) pe)] with x hx
  exact trim_zero (by simpa [Metric.mem_ball,Real.dist_eq] using (show dist (u x) 0 < ε from hx).le)

theorem trim_div {u : Space → ℝ} {Y : Space → Space}
    (cu : ContDiff ℝ 1 u) (cy : ContDiff ℝ 1 Y) {x : Space}
    (grad : ∀ v, fderiv ℝ u x v = inner ℝ (Y x) v)
    (harm : fieldDiv Y x = 0) (ε : ℝ) :
    fieldDiv ((trim ε ∘ u) • Y) x = max (|u x|-ε) 0 * ‖Y x‖^2 := by
  have h := (trim_deriv ε (u x)).comp_hasFDerivAt x
    (cu.differentiable one_ne_zero x).hasFDerivAt
  change fieldDiv (fun y => (trim ε ∘ u) y • Y y) x = _
  rw [fieldDiv_smul h.differentiableAt (cy.differentiable one_ne_zero x),harm,
    mul_zero,add_zero,QSRank.along,h.fderiv,smul_apply,
    smul_eq_mul,grad,real_inner_self_eq_norm_sq]

end SmoothBoundary

end PlasmaLean.Circular.CoilControl

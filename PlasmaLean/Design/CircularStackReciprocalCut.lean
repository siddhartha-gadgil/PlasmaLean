/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackReciprocalGauss

/-! # A cutoff supported where a pair of potentials stays away from zero -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow



namespace SmoothBoundary

open Construction.Flow.Persist Axis Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical

def ramp (s : ℝ) := Real.smoothTransition (s-1)

theorem ramp_reg : ContDiff ℝ 1 ramp := by
  have h : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  exact h.comp (contDiff_id.sub contDiff_const)

theorem ramp_zero {s : ℝ} (h : s ≤ 1) : ramp s = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

theorem ramp_one {s : ℝ} (h : 2 ≤ s) : ramp s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem ramp_bound (s : ℝ) : |ramp s| ≤ 1 := by
  rw [ramp,abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem ramp_deriv : ∃ C : ℝ, ∀ t : ℝ, ‖deriv ramp t‖ * t ≤ C := by
  have c : Continuous (fun t => ‖deriv ramp t‖ * t) :=
    ramp_reg.continuous_deriv_one.norm.mul continuous_id
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn c.continuousOn
  refine ⟨max C 0,fun t => ?_⟩
  by_cases h : t ∈ Icc (1:ℝ) 2
  · exact (le_abs_self _).trans ((hC t h).trans (le_max_left _ _))
  have z : deriv ramp t = 0 := by
    rcases not_and_or.mp (show ¬ (1 ≤ t ∧ t ≤ 2) from h) with ht | ht
    · have e : ramp =ᶠ[𝓝 t] fun _ => 0 :=
        (gt_mem_nhds (lt_of_not_ge ht)).mono fun _ hy => ramp_zero (le_of_lt hy)
      rw [e.deriv_eq,deriv_const]
    have e : ramp =ᶠ[𝓝 t] fun _ => 1 :=
      (lt_mem_nhds (lt_of_not_ge ht)).mono fun _ hy => ramp_one (le_of_lt hy)
    rw [e.deriv_eq,deriv_const]
  simp [z]

def cutoff (s : Space → ℝ) (t : ℝ) (x : Space) := ramp (t * s x)

theorem cutoff_reg {s : Space → ℝ} (cs : ContDiff ℝ 1 s) (t : ℝ) :
    ContDiff ℝ 1 (cutoff s t) := ramp_reg.comp (contDiff_const.mul cs)

theorem cutoff_compact {s : Space → ℝ} (dec : Tendsto s (cocompact Space) (𝓝 0)) (t : ℝ) :
    HasCompactSupport (cutoff s t) := by
  rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact]
  have d : Tendsto (fun x => t * s x) (cocompact Space) (𝓝 0) := by
    simpa using dec.const_mul t
  filter_upwards [d (gt_mem_nhds zero_lt_one)] with x hx
  exact ramp_zero (le_of_lt hx)

theorem cutoff_one {s : Space → ℝ} (cs : Continuous s) {x : Space} (p : 0 < s x) :
    ∀ᶠ t in atTop, cutoff s t =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [eventually_gt_atTop (2 / s x)] with t ht
  have c : Continuous (fun y => t*s y) := continuous_const.mul cs
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds ((div_lt_iff₀ p).mp ht))] with y hy
  exact ramp_one (le_of_lt hy)

theorem cutoff_control {s : Space → ℝ} (cs : ContDiff ℝ 1 s)
    {C : ℝ} (bd : ∀ t : ℝ, ‖deriv ramp t‖ * t ≤ C)
    {x v : Space} {M : ℝ} (pm : 0 ≤ M) (h : ‖fderiv ℝ s x v‖ ≤ s x * M)
    {t : ℝ} (pt : 0 ≤ t) : ‖fderiv ℝ (cutoff s t) x v‖ ≤ C*M := by
  have d := (cs.differentiable one_ne_zero x).hasFDerivAt.const_smul t
  have e := (ramp_reg.differentiable one_ne_zero (t*s x)).hasDerivAt.comp_hasFDerivAt x d
  change ‖fderiv ℝ (ramp ∘ (t • s)) x v‖ ≤ _
  rw [e.fderiv,smul_apply,smul_apply,norm_smul,norm_smul,Real.norm_eq_abs t,abs_of_nonneg pt]
  change ‖deriv ramp (t*s x)‖ * _ ≤ _
  calc
    _ ≤ ‖deriv ramp (t*s x)‖ * (t * (s x*M)) := by gcongr
    _ = ‖deriv ramp (t*s x)‖ * (t*s x) * M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (bd _) pm

end SmoothBoundary

end PlasmaLean.Circular.CoilControl

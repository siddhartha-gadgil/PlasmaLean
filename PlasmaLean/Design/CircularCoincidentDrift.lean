/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCurrentConstruction

/-! # Linear displacement of the zero-period winding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace PeriodFamily

theorem zero_drift {a γ R : ℝ} {F : ℝ → ℂ → ℂ} (p : PeriodFamily a γ R F)
    (hp : 0 < γ) (ha : a ∈ retained γ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y ∈ patch a γ R,
      (F y t).re = 0 → |y-a| < K*t := by
  have ma : a ∈ patch a γ R := ⟨retained_mono hp ha (by norm_num),by simp [p.radius.le]⟩
  have pl := p.lower
  have der := (p.analytic ma).differentiableAt.hasDerivAt
  have lim := (hasDerivAt_iff_tendsto_slope.mp der).mono_left (nhdsGT_le_nhdsNE 0)
  let C := |deriv (realJet F 0 a) 0| + 1
  have pc : 0 < C := by unfold C; positivity
  refine ⟨C/p.l,by positivity,?_⟩
  filter_upwards [p.slope,lim.abs.eventually (gt_mem_nhds
    (show |deriv (realJet F 0 a) 0| < C by unfold C; linarith)),self_mem_nhdsWithin]
    with t ord bd pos
  change 0 < t at pos
  simp only [slope_def_field,realJet,iteratedDeriv_zero,Complex.ofReal_zero,p.zero,sub_zero,
    abs_div,abs_of_pos pos] at bd
  obtain ⟨l,h⟩ := abs_lt.mp ((div_lt_iff₀ pos).mp bd)
  intro y hy zero
  rw [div_mul_eq_mul_div,lt_div_iff₀ pl]
  rcases le_total a y with le|le
  · have e := (ord a ma y hy le).1
    simp only [realJet,iteratedDeriv_zero,zero] at e
    rw [abs_of_nonneg (sub_nonneg.mpr le)]
    linarith
  · have e := (ord y hy a ma le).1
    simp only [realJet,iteratedDeriv_zero,zero] at e
    rw [abs_of_nonpos (sub_nonpos.mpr le)]
    linarith

end PeriodFamily

end PlasmaLean.Circular.CoilControl

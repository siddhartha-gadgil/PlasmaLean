/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWindingMetric
public import PlasmaLean.Design.CircularGapBand

/-! # Nonzero current at winding separation of order two thirds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace PeriodFamily
variable {a γ R : ℝ} {F : ℝ → ℂ → ℂ} (p : PeriodFamily a (2*γ) R F)

theorem cube_lim : Tendsto (fun u : ℝ => u^3) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using ((continuous_pow 3).tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)),?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu using pow_pos (show 0 < u from hu) _

include p in
theorem separated (pg : 0 < γ) (lg : γ ≤ 1) (ha : a ∈ retained (2*γ) 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ u : ℝ in 𝓝[>] 0,
      ∃ x ∈ patch a (2*γ) R, u^2 < |x-a| ∧ |x-a| < 2*u^2 ∧ 0 < a*(x-a) ∧
        0 < a*(F x ↑(u^3 : ℝ)).re ∧ c*u^2 < |(F x ↑(u^3 : ℝ)).re| ∧
        |(F x ↑(u^3 : ℝ)).re| < C*u^2 := by
  have ma : a ∈ patch a (2*γ) R := ⟨retained_mono (by positivity) ha (by norm_num),
    by simp [p.radius.le]⟩
  have pl := p.lower
  have pu := p.upper
  refine ⟨p.l/2,2*p.L+p.l/2,by positivity,by positivity,?_⟩
  have der := (p.analytic ma).differentiableAt.hasDerivAt
  have lim := (hasDerivAt_iff_tendsto_slope.mp der).mono_left (nhdsGT_le_nhdsNE 0)
  have base := (lim.comp cube_lim).mul (tendsto_id.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  rw [mul_zero] at base
  have rad : ∀ᶠ u : ℝ in 𝓝[>] 0, 2*u^2 < R :=
    (show Continuous (fun u : ℝ => 2*u^2) by fun_prop).continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (by simpa using p.radius : 2*(0:ℝ)^2 < R))
  filter_upwards [cube_lim.eventually p.slope,retained_band pg lg ha,rad,
    base.abs.eventually (gt_mem_nhds (by simpa using half_pos pl : |(0:ℝ)| < p.l/2)),
    self_mem_nhdsWithin] with u ord pick small bd pos
  change 0 < u at pos
  have q := sq_pos_of_pos pos
  have b : |(F a ↑(u^3 : ℝ)).re| < p.l/2*u^2 := by
    simp only [Function.comp_apply,id_eq,slope_def_field,realJet,iteratedDeriv_zero,
      Complex.ofReal_zero,p.zero,sub_zero,abs_mul,abs_div,abs_of_pos pos,
      abs_of_pos (pow_pos pos 3)] at bd
    field_simp at bd
    linarith
  obtain ⟨x,hx,lo,hi,sg⟩ := pick
  have mx : x ∈ patch a (2*γ) R := by
    rw [patch,mul_div_cancel_left₀ γ two_ne_zero]
    obtain ⟨l,r⟩ := abs_lt.mp (hi.trans small)
    exact ⟨hx,by constructor <;> linarith⟩
  refine ⟨x,mx,lo,hi,sg,?_⟩
  obtain ⟨bl,br⟩ := abs_lt.mp b
  rcases mul_pos_iff.mp sg with ⟨ap,xp⟩|⟨an,xn⟩
  · have e := ord a ma x mx (by linarith)
    simp only [realJet,iteratedDeriv_zero] at e
    rw [abs_of_pos xp] at lo hi
    have l := mul_lt_mul_of_pos_left lo pl
    have h := mul_lt_mul_of_pos_left hi pu
    have sign : 0 < (F x ↑(u^3 : ℝ)).re := by linarith [e.1,mul_pos pl q]
    rw [abs_of_pos sign]
    exact ⟨mul_pos ap sign,by linarith [e.1],by linarith [e.2]⟩
  · have e := ord x mx a ma (by linarith)
    simp only [realJet,iteratedDeriv_zero] at e
    rw [abs_of_neg xn] at lo hi
    have l := mul_lt_mul_of_pos_left lo pl
    have h := mul_lt_mul_of_pos_left hi pu
    have sign : (F x ↑(u^3 : ℝ)).re < 0 := by linarith [e.1,mul_pos pl q]
    rw [abs_of_neg sign]
    exact ⟨mul_pos_of_neg_of_neg an sign,by linarith [e.1],by linarith [e.2]⟩

end PeriodFamily

end PlasmaLean.Circular.CoilControl

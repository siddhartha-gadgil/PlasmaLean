/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnCorrelationSplit
public import PlasmaLean.Design.CircularMovingGraphBurnTaylorSphere

/-! # Gaussian correlation under independent rotations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace


variable {f : Space → ℝ} {m d : ℝ}

/-- The component orthogonal to constants and the centered radial quadratic. -/
def radialRest (f : Space → ℝ) (m d : ℝ) (x : Space) :=
  f x - d * centeredRadius x - m

theorem rest_moments (mf : Measurable f) (sf : Integrable (fun x => f x ^ 2) standard)
    (mean : ∫ x, f x ∂standard = m)
    (coeff : ∫ x, f x * centeredRadius x ∂standard = d*(3/2)) :
    Integrable (fun x => radialRest f m d x ^ 2) standard ∧
    (∫ x, radialRest f m d x ∂standard) = 0 ∧
    (∫ x, radialRest f m d x * centeredRadius x ∂standard) = 0 := by
  have fl := (memLp_two_iff_integrable_sq mf.aestronglyMeasurable).mpr sf
  have h : MemLp (radialRest f m d) 2 standard :=
    (fl.sub (centeredRadius_lp.const_mul d)).sub (memLp_const m)
  have i := fl.integrable (by norm_num)
  have j := centeredRadius_lp.integrable (by norm_num)
  have y : Integrable (fun x => f x - d*centeredRadius x) standard := i.sub (j.const_mul d)
  refine ⟨(memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h,?_,?_⟩
  · unfold radialRest
    rw [integral_sub y (integrable_const _),integral_sub i (j.const_mul _),integral_const_mul,
      centeredRadius_mean,mean,integral_const,probReal_univ,one_smul]
    ring
  have z : Integrable (fun x => f x * centeredRadius x) standard :=
    fl.integrable_mul centeredRadius_lp
  have w : Integrable (fun x => f x * centeredRadius x - d * centeredRadius x ^ 2) standard :=
    z.sub (centeredRadius_sq.const_mul d)
  have e (x : Space) : radialRest f m d x * centeredRadius x =
      f x * centeredRadius x - d * centeredRadius x ^ 2 - m * centeredRadius x := by
    unfold radialRest; ring
  simp_rw [e]
  rw [integral_sub w (j.const_mul _),integral_sub z (centeredRadius_sq.const_mul _),
    integral_const_mul,integral_const_mul,centeredRadius_mean,centeredRadius_var,coeff]
  ring

theorem correlation_pair (sf : Integrable (fun x => f x ^ 2) standard)
    (mean : ∫ x, f x ∂standard = m)
    (coeff : ∫ x, f x * centeredRadius x ∂standard = d*(3/2))
    (rad : ∃ F : ℝ → ℝ, ∀ x, f x = F ‖x‖)
    (c : ContDiff ℝ 4 (radialRest f m d))
    {C : ℝ} (bd : ∀ x, ‖iteratedFDeriv ℝ 4 (radialRest f m d) x‖ ≤ C)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : a+b=1)
    (pair : a^2+b^2 ≤ 0.522) (four : a^4+b^4 ≤ 0.16) :
    correlation f a + correlation f b ≤
      2*m^2+0.16*(correlation f 1-m^2)+0.362*((3/2)*d^2) := by
  let h := radialRest f m d
  have mh : Measurable h := c.continuous.measurable
  have e : (fun x => h x + d * centeredRadius x + m) = f := by
    funext x
    unfold h radialRest
    ring
  have mf : Measurable f := by
    rw [← e]
    exact (mh.add (measurable_const.mul centeredRadius_meas)).add measurable_const
  obtain ⟨sh,zero,orth⟩ := rest_moments mf sf mean coeff
  have hr : ∃ F : ℝ → ℝ, ∀ x, h x = F ‖x‖ := by
    obtain ⟨F,hF⟩ := rad
    exact ⟨fun r => F r - d * (r^2-3/2) - m, fun x => by
      unfold h radialRest centeredRadius; rw [hF]⟩
  have near := correlation_order_four hr c sh bd zero orth
  have ea := (le_abs_self _).trans (correlation_bound mh sh near ha (by linarith))
  have eb := (le_abs_self _).trans (correlation_bound mh sh near hb (by linarith))
  have z : 0 ≤ correlation h 1 := by
    rw [correlation_one]; exact integral_nonneg fun _ => sq_nonneg _
  have split (t : ℝ) (ht : t^2 ≤ 1) :
      correlation f t = correlation h t + (3/2)*d^2*t^2 + m^2 := by
    rw [← e]; exact correlation_split mh sh zero orth m d ht
  rw [split a (pow_le_one₀ ha.le (by linarith)),split b (pow_le_one₀ hb.le (by linarith)),
    split 1 (by norm_num)]
  linarith only [ea,eb,mul_le_mul_of_nonneg_left four z,
    mul_le_mul_of_nonneg_left pair (sq_nonneg d)]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn

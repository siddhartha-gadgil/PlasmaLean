/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonicDrift
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeightIntegral
public import PlasmaLean.Design.CircularMovingGraphRelColumnRadialCut

/-! # Derivative estimates independent of the length of the normal interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

namespace Radial
open Change.Harmonic
open AngleTest

variable {s P Z h C : ℝ}

theorem line_slope (p : 0 < s) (c : 0 ≤ C) (a : ∀ t, |deriv (scaled s) t| ≤ C/s)
    (y v : Y) : |fderiv ℝ (line s) y v| ≤ C/s * ‖v‖ := by
  have d := ((smooth s).differentiable (by simp) y.1).hasDerivAt.comp_hasFDerivAt y
    (ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt
  change |fderiv ℝ (scaled s ∘ Prod.fst) y v| ≤ _
  rw [d.fderiv]
  change |deriv (scaled s) y.1 * v.1| ≤ _
  rw [abs_mul]
  exact mul_le_mul (a _) (by rw [← Real.norm_eq_abs]; exact norm_fst_le v)
    (abs_nonneg _) (div_nonneg c p.le)

theorem radial_slope (p : 0 < s) (c : 0 ≤ C) (a : ∀ t, |deriv (scaled s) t| ≤ C/s)
    (y v : Y) : |fderiv ℝ (rad s) y v| ≤ C/s * ‖v‖ := by
  by_cases k : ‖y.2‖ < s
  · rw [(near p k).fderiv_eq]
    simp
    positivity
  have u := p.trans_le (not_lt.mp k)
  let z := fun t : ℝ => y + t • v
  have z0 : z 0 = y := by simp [z]
  have j : HasDerivAt z v 0 := by
    simpa [z] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  have d := ((rad_smooth p).differentiable (by simp) (z 0)).hasFDerivAt.comp_hasDerivAt 0 j
  have g := Compensated.norm_rate j.snd (by simpa [z0] using u)
  have t := ((smooth s).differentiable (by simp) ‖(z 0).2‖).hasDerivAt.comp 0 g
  have eq := d.unique t
  rw [z0] at eq
  rw [eq,abs_mul,abs_div,abs_norm]
  apply mul_le_mul (a _) _ (by positivity) (by positivity)
  rw [div_le_iff₀ u,mul_comm]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (norm_snd_le v) (norm_nonneg _))

private theorem join {f g : Y → ℝ} (cf : ContDiff ℝ ∞ f) (cg : ContDiff ℝ ∞ g)
    (y v : Y) (a : f y ∈ Icc (0:ℝ) 1) (b : g y ∈ Icc (0:ℝ) 1) :
    |fderiv ℝ (fun x => f x * g x) y v| ≤
      |fderiv ℝ g y v| + |fderiv ℝ f y v| := by
  erw [fderiv_mul (cf.differentiable (by simp) y) (cg.differentiable (by simp) y)]
  change |f y * fderiv ℝ g y v + g y * fderiv ℝ f y v| ≤ _
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg a.1,abs_of_nonneg b.1]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) a.2)
    (mul_le_of_le_one_left (abs_nonneg _) b.2)

theorem slope (z : 1 ≤ Z) (p : 1 ≤ P) (l : 0 < h) (c : 0 ≤ C)
    (a : ∀ s : ℝ, 0 < s → ∀ t, |deriv (scaled s) t| ≤ C/s)
    (y v : Y) :
    |fderiv ℝ (ringCut Z P h) y v| ≤ |fderiv ℝ (rad h) y v| + 2*C*‖v‖ := by
  have zp := zero_lt_one.trans_le z
  have pp := zero_lt_one.trans_le p
  have i : line Z y ∈ Icc (0:ℝ) 1 := range_scaled _ _
  have j : rad P y ∈ Icc (0:ℝ) 1 := range_scaled _ _
  have k : rad h y ∈ Icc (0:ℝ) 1 := range_scaled _ _
  have t := join ((line_smooth Z).mul (rad_smooth pp))
    (contDiff_const (c:=(1:ℝ)) |>.sub (rad_smooth l)) y v
    ⟨mul_nonneg i.1 j.1,(mul_le_of_le_one_right i.1 j.2).trans i.2⟩
    ⟨sub_nonneg.mpr k.2,sub_le_self _ k.1⟩
  apply t.trans
  have f : fderiv ℝ (fun x => 1 - rad h x) y v = -fderiv ℝ (rad h) y v := by
    erw [fderiv_const_sub]
    rfl
  rw [f,abs_neg]
  apply add_le_add le_rfl
  refine (join (line_smooth Z) (rad_smooth pp) y v i j).trans ?_
  have x := (line_slope zp c (a Z zp) y v).trans
    (mul_le_mul_of_nonneg_right (div_le_self c z) (norm_nonneg _))
  have w := (radial_slope pp c (a P pp) y v).trans
    (mul_le_mul_of_nonneg_right (div_le_self c p) (norm_nonneg _))
  linarith only [x,w]

end Radial
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change

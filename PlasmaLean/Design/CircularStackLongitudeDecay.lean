/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackLongitude
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # A finite limit for exterior potentials with cubic gradient decay -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.ExteriorDecay



open CoilControl
open scoped RealInnerProductSpace

open PhaseData



open Metric


variable {h : Space → ℝ} {B : Space → Space} {R C : ℝ}
    (pr : 0 < R) (pc : 0 < C)
    (dh : ∀ x, R < ‖x‖ → HasFDerivAt h (innerSL ℝ (B x)) x)
    (bd : ∀ x, R < ‖x‖ → ‖B x‖ ≤ C / ‖x‖^2)

include pr pc dh bd

theorem ray_limit (e : Space) (he : ‖e‖ = 1) :
    ∃ a, Tendsto (fun r : ℝ => h (r • e)) atTop (𝓝 a) := by
  let f := fun t : ℝ => h (t⁻¹ • e)
  let d := fun t : ℝ => ⟪B (t⁻¹ • e),(-1/t^2) • e⟫
  let I := Ioo 0 R⁻¹
  have eq (t) (ht : t ∈ I) : ‖t⁻¹ • e‖ = t⁻¹ := by
    rw [norm_smul,he,mul_one,Real.norm_of_nonneg (inv_nonneg.mpr ht.1.le)]
  have far (t) (ht : t ∈ I) : R < ‖t⁻¹ • e‖ := by
    rw [eq t ht]
    exact (lt_inv_comm₀ pr ht.1).mpr ht.2
  have df (t) (ht : t ∈ I) : HasDerivWithinAt f (d t) I t := by
    have der : HasDerivAt (fun s : ℝ => s⁻¹ • e) ((-1/t^2) • e) t :=
      ((hasDerivAt_id' t).inv ht.1.ne').smul_const e
    exact ((dh _ (far t ht)).comp_hasDerivAt (f := fun s : ℝ => s⁻¹ • e) t der).hasDerivWithinAt
  have small (t) (ht : t ∈ I) : ‖d t‖ ≤ C := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_smul,he,mul_one,norm_div,norm_neg,norm_one,Real.norm_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_right (bd _ (far t ht)) (by positivity : 0 ≤ 1/t^2)).trans ?_
    rw [eq t ht]
    have := ht.1
    field_simp
    exact le_rfl
  have c : Cauchy (Filter.map f (𝓝[>] 0)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε pe
    let δ := min R⁻¹ (ε/C)
    have pd : 0 < δ := lt_min (inv_pos.mpr pr) (div_pos pe pc)
    refine ⟨f '' Ioo 0 δ,Filter.image_mem_map (Ioo_mem_nhdsGT pd),?_⟩
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
    rw [dist_eq_norm]
    have sub : Ioo 0 δ ⊆ I := Ioo_subset_Ioo le_rfl (min_le_left _ _)
    refine ((convex_Ioo (0:ℝ) R⁻¹).norm_image_sub_le_of_norm_hasDerivWithin_le
      df small (sub ht) (sub hs)).trans_lt ?_
    rw [mul_comm,← lt_div_iff₀ pc,Real.norm_eq_abs]
    exact lt_of_lt_of_le (abs_lt.mpr ⟨neg_lt_sub_iff_lt_add.mpr (ht.2.trans (lt_add_of_pos_right _ hs.1)),sub_lt_self _ ht.1 |>.trans hs.2⟩)
      (min_le_right _ _)
  obtain ⟨a,ha⟩ := CompleteSpace.complete c
  have lim : Tendsto f (𝓝[>] 0) (𝓝 a) := ha
  exact ⟨a,by simpa [f,Function.comp_def] using lim.comp tendsto_inv_atTop_nhdsGT_zero⟩

theorem radial_leg {x y : Space} (rx : R < ‖x‖) (eq : ‖y‖ = ‖x‖)
    (dot : 0 ≤ ⟪x,y⟫) : dist (h x) (h (x + y)) ≤ C / ‖x‖ := by
  let f := fun t : ℝ => h (x + t • y)
  let d := fun t : ℝ => ⟪B (x + t • y), y⟫
  have lo (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖x‖ ≤ ‖x + t • y‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_add_sq_real,real_inner_smul_right]
    have := ht.1
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (sq_nonneg _))
  have df (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivWithinAt f (d t) (Icc (0:ℝ) 1) t := by
    have der : HasDerivAt (fun s : ℝ => x + s • y) y t := by
      simpa using ((hasDerivAt_id' t).smul_const y).const_add x
    exact ((dh _ (rx.trans_le (lo t ht))).comp_hasDerivAt (f := fun s : ℝ => x+s • y) t der).hasDerivWithinAt
  have px := pr.trans rx
  have small (t) (ht : t ∈ Icc (0:ℝ) 1) : ‖d t‖ ≤ C / ‖x‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [eq]
    have bound : ‖B (x+t • y)‖ ≤ C / ‖x‖^2 :=
      (bd _ (rx.trans_le (lo t ht))).trans (div_le_div_of_nonneg_left pc.le
        (by positivity) (pow_le_pow_left₀ (norm_nonneg _) (lo t ht) 2))
    refine (mul_le_mul_of_nonneg_right bound (norm_nonneg _)).trans ?_
    field_simp
    exact le_rfl
  have est := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le df small
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [dist_comm,dist_eq_norm]
  simpa [f] using est

theorem radial_turn {x y : Space} (rx : R < ‖x‖) (eq : ‖y‖ = ‖x‖)
    (dot : 0 ≤ ⟪x,y⟫) : dist (h x) (h y) ≤ 2 * (C / ‖x‖) := by
  have a := radial_leg pr pc dh bd rx eq dot
  have b := radial_leg pr pc dh bd (rx.trans_eq eq.symm) eq.symm
    (show 0 ≤ ⟪y,x⟫ by rw [real_inner_comm]; exact dot)
  rw [add_comm y x,eq,dist_comm] at b
  rw [two_mul]
  exact (dist_triangle _ _ _).trans (add_le_add a b)

theorem reference_ray {x : Space} (rx : R < ‖x‖) (e v : Space) (he : ‖e‖ = 1)
    (hv : ‖v‖ = 1) (orth : ⟪e,v⟫ = 0) :
    dist (h (‖x‖ • e)) (h x) ≤ 6 * (C / ‖x‖) := by
  let u := ‖x‖ • e
  let w := ‖x‖ • v
  have eu : ‖u‖ = ‖x‖ := by simp [u,norm_smul,he]
  have ew : ‖w‖ = ‖x‖ := by simp [w,norm_smul,hv]
  have op : ⟪u,w⟫ = 0 := by simp [u,w,real_inner_smul_left,real_inner_smul_right,orth]
  change dist (h u) (h x) ≤ _
  have pos : 0 ≤ C / ‖x‖ := by positivity
  rcases le_total 0 ⟪x,u⟫ with hx|hx
  · rw [dist_comm]
    exact (radial_turn pr pc dh bd rx eu hx).trans (by gcongr; norm_num)
  have a := radial_turn pr pc dh bd (rx.trans_eq eu.symm) (ew.trans eu.symm) op.ge
  have b := radial_turn pr pc dh bd (rx.trans_eq ew.symm)
    ((norm_neg u).trans (eu.trans ew.symm))
    (by rw [inner_neg_right,real_inner_comm,op,neg_zero])
  have c := radial_turn pr pc dh bd rx ((norm_neg u).trans eu) (by rw [inner_neg_right]; exact neg_nonneg.mpr hx)
  rw [eu] at a
  rw [ew] at b
  rw [dist_comm] at c
  exact (dist_triangle _ (h w) _).trans ((add_le_add a
    ((dist_triangle _ (h (-u)) _).trans (add_le_add b c))).trans (by ring_nf; exact le_rfl))

theorem at_infinity : ∃ a, Tendsto h (cocompact Space) (𝓝 a) := by
  let e := coordVec 0
  let v := coordVec 1
  have he : ‖e‖ = 1 := by simp [e,coordVec]
  have hv : ‖v‖ = 1 := by simp [v,coordVec]
  have orth : ⟪e,v⟫ = 0 := by simp [e,v,coordVec,PiLp.inner_apply]
  obtain ⟨a,lim⟩ := ray_limit pr pc dh bd e he
  have top : Tendsto (fun x : Space => ‖x‖) (cocompact Space) atTop :=
    tendsto_norm_cocompact_atTop
  refine ⟨a,(lim.comp top).congr_dist ?_⟩
  have z : Tendsto (fun x : Space => 6 * (C / ‖x‖)) (cocompact Space) (𝓝 0) := by
    simpa [div_eq_mul_inv] using (top.inv_tendsto_atTop.const_mul C).const_mul 6
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [top (eventually_gt_atTop R)] with x hx
  exact reference_ray pr pc dh bd hx e v he hv orth

end Persist.ExteriorDecay
end PlasmaLean.Circular.Construction.Flow

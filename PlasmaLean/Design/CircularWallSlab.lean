/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCurved

/-! # Quadratic limit in an oriented normal slab -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric MeasureTheory Filter Topology

open Filter Topology

theorem normal_slab {F a h : ℝ → ℝ} {d f : ℝ}
    (df : HasDerivAt F d 0) (zf : F 0 = 0) (za : a 0 = 1)
    (dh : HasDerivAt h f 0) (zh : h 0 = 0) (cf : Continuous F) (ca : Continuous a) :
    Tendsto (fun s => (∫ r in (0:ℝ)..h s, F r * a r) / s^2) (𝓝[≠] 0) (𝓝 (d*f^2/2)) := by
  have cs : Continuous (dslope F 0) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases e : x = 0
    · subst x
      exact continuousAt_dslope_same.mpr df.differentiableAt
    exact (continuousAt_dslope_of_ne e).mpr cf.continuousAt
  let J := fun u : ℝ => ∫ t in (0:ℝ)..1, t * dslope F 0 (u*t) * a (u*t)
  have cj : Continuous J := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    fun_prop
  have base : J 0 = d/2 := by
    simp only [J,zero_mul,dslope_same,df.deriv,za,mul_one,intervalIntegral.integral_mul_const]
    rw [integral_id]
    ring
  have fac (u : ℝ) : (∫ r in (0:ℝ)..u, F r * a r) = u^2 * J u := by
    have sub := intervalIntegral.smul_integral_comp_mul_left
      (a := (0:ℝ)) (b := 1) (fun r => F r * a r) u
    simp only [smul_eq_mul,mul_zero,mul_one] at sub
    rw [← sub,sq,mul_assoc]
    congr 1
    unfold J
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    have e := sub_smul_dslope F 0 (u*t)
    simp only [sub_zero,smul_eq_mul,zf] at e
    dsimp only
    rw [← e]
    ring
  have hl : Tendsto (dslope h 0) (𝓝 0) (𝓝 f) := by
    simpa [dslope_same,dh.deriv] using (continuousAt_dslope_same.mpr dh.differentiableAt).tendsto
  have hj : Tendsto (fun s => J (h s)) (𝓝 0) (𝓝 (d/2)) := by
    simpa [Function.comp_def,zh,base] using (cj.continuousAt.comp dh.continuousAt).tendsto
  rw [show d*f^2/2 = f^2*(d/2) by ring]
  apply (((hl.pow 2).mul hj).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s ≠ 0 at hs
  have e := sub_smul_dslope h 0 s
  simp only [sub_zero,smul_eq_mul,zh] at e
  rw [fac]
  change dslope h 0 s ^ 2 * J (h s) = _
  rw [← e]
  field_simp

theorem normal_slab_local {F a h : ℝ → ℝ} {d f : ℝ}
    (df : HasDerivAt F d 0) (zf : F 0 = 0) (za : a 0 = 1)
    (dh : HasDerivAt h f 0) (zh : h 0 = 0)
    (cf : ∀ᶠ x in 𝓝 (0:ℝ), ContinuousAt F x) (ca : ∀ᶠ x in 𝓝 (0:ℝ), ContinuousAt a x) :
    Tendsto (fun s => (∫ r in (0:ℝ)..h s, F r * a r) / s^2) (𝓝[≠] 0) (𝓝 (d*f^2/2)) := by
  obtain ⟨δ,pδ,good⟩ := nhds_basis_closedBall.mem_iff.mp (cf.and ca)
  let clamp := fun x : ℝ => max (-δ) (min x δ)
  have cc : Continuous clamp := by unfold clamp; fun_prop
  have mem (x) : clamp x ∈ closedBall (0:ℝ) δ := by
    rw [mem_closedBall,Real.dist_eq,sub_zero,abs_le]
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩
  have eq (x) (hx : x ∈ Icc (-δ) δ) : clamp x = x :=
    (congrArg (max (-δ)) (min_eq_left hx.2)).trans (max_eq_right hx.1)
  have zero : clamp 0 = 0 := eq _ ⟨by linarith,pδ.le⟩
  have cf' : Continuous (F ∘ clamp) := continuous_iff_continuousAt.mpr
    fun x => (good (mem x)).1.comp cc.continuousAt
  have ca' : Continuous (a ∘ clamp) := continuous_iff_continuousAt.mpr
    fun x => (good (mem x)).2.comp cc.continuousAt
  have near : Icc (-δ) δ ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (neg_lt_zero.mpr pδ) pδ
  have df' : HasDerivAt (F ∘ clamp) d 0 := df.congr_of_eventuallyEq (by
    filter_upwards [near] with x hx
    exact congrArg F (eq x hx))
  apply (normal_slab df' (by simp [zero,zf]) (by simp [zero,za]) dh zh cf' ca').congr'
  have small : ∀ᶠ s in 𝓝 (0:ℝ), h s ∈ Icc (-δ) δ :=
    dh.continuousAt.tendsto (by rwa [zh])
  filter_upwards [small.filter_mono nhdsWithin_le_nhds] with s hs
  have sub : uIcc (0:ℝ) (h s) ⊆ Icc (-δ) δ :=
    uIcc_subset_Icc ⟨by linarith,pδ.le⟩ hs
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  simp [eq x (sub hx)]

end Persist

end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularUniformCauchyReal
public import PlasmaLean.Design.CircularGermGeometry


/-! # From bounded scalar potentials to uniform analytic surface gradients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Cauchy

open Fields Filter Topology Metric PlasmaLean.Circular.CoilControl.Newton

variable {ι : Type*} {x : Plane} {X : ι → Plane → Space}

theorem UniformData.add {Y : ι → Plane → Space} (hx : UniformData X x)
    (hy : UniformData Y x) : UniformData (fun i y => X i y + Y i y) x := by
  obtain ⟨A,r,M,pr,aa,ba,ea⟩ := hx
  obtain ⟨B,s,N,ps,ab,bb,eb⟩ := hy
  refine ⟨fun i z => A i z + B i z,min r s,M+N,lt_min pr ps,?_,?_,?_⟩
  · exact fun i z hz => (aa i z (ball_subset_ball (min_le_left _ _) hz)).add
      (ab i z (ball_subset_ball (min_le_right _ _) hz))
  · exact fun i z hz => (norm_add_le _ _).trans
      (add_le_add (ba i z (ball_subset_ball (min_le_left _ _) hz))
        (bb i z (ball_subset_ball (min_le_right _ _) hz)))
  filter_upwards [ea,eb] with y a b i
  rw [map_add,a,b]

theorem uniform_partial {F : ι → Label} {W : ι → Angular} {r M : ℝ}
    (pr : 0 < r) (an : ∀ i, AnalyticOnNhd ℂ (W i) (ball (embedPoint x) r))
    (bd : ∀ i, ∀ z ∈ ball (embedPoint x) r, ‖W i z‖ ≤ M)
    (sl : ∀ i, slice (W i) = F i) {Y : Map3} (ay : AnalyticAt ℝ Y x) (v : Plane) :
    UniformData (fun i y => fderiv ℝ (F i) y v • Y y) x := by
  obtain ⟨A,da,ea⟩ := lift_vector ay
  have small : ∀ᶠ z in 𝓝 (embedPoint x), ‖A z‖ < ‖A (embedPoint x)‖+1 :=
    da.continuousAt.norm.tendsto.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨s,ps,sub⟩ := Metric.mem_nhds_iff.mp
    (da.eventually_analyticAt.and (small.and (ball_mem_nhds _ (half_pos pr))))
  let P := fun i z => fderiv ℂ (W i) z (embedPoint v)
  refine ⟨fun i z => P i z • A z,s,(2*M/(r/2)*‖embedPoint v‖)*(‖A (embedPoint x)‖+1),ps,?_,?_,?_⟩
  · intro i z hz
    have h := an i z (ball_subset_ball (half_le_self pr.le) (sub hz).2.2)
    have a : AnalyticAt ℂ (P i) z :=
      ((ContinuousLinearMap.apply ℂ ℂ (embedPoint v)).analyticAt _).comp h.fderiv
    exact a.smul (sub hz).1
  · intro i z hz
    have b := ball_derivative (half_pos pr) (an i) (bd i) (y := z)
      (by rw [sub_half]; exact (sub hz).2.2)
    have t : ‖P i z‖ ≤ 2*M/(r/2)*‖embedPoint v‖ :=
      ((fderiv ℂ (W i) z).le_opNorm _).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))
    rw [norm_smul]
    exact mul_le_mul t (sub hz).2.1.le (norm_nonneg _) ((norm_nonneg _).trans t)
  have c : Continuous embedPoint := by unfold embedPoint; fun_prop
  filter_upwards [ea,(c.tendsto x).eventually (ball_mem_nhds _ pr)] with y hy hz i
  have d := (an i _ hz).differentiableAt
  have ds : fderiv ℝ (F i) y v = (P i (embedPoint y)).re := by
    rw [← sl]
    have h := Complex.reCLM.hasFDerivAt.comp y
      ((d.hasFDerivAt.restrictScalars ℝ).comp y base.hasFDerivAt)
    exact DFunLike.congr_fun h.fderiv v
  rw [hy,project_smul,ds]

end PlasmaLean.Circular.Construction.Flow.Cauchy

namespace PlasmaLean.Circular.CoilControl.Newton
open Set Metric PlasmaLean.Circular.Construction PlasmaLean.Circular.Construction.Flow

private theorem gradient_split (K : Map3) (F : Label) (y : Plane) :
    surfaceGrad K F y = fderiv ℝ F y (1,0) • surfaceGrad K Prod.fst y +
      fderiv ℝ F y (0,1) • surfaceGrad K Prod.snd y := by
  simp [surfaceGrad,hasFDerivAt_fst.fderiv,hasFDerivAt_snd.fderiv,div_eq_mul_inv]
  module

theorem uniform_gradient {ι : Type*} {K : Map3} {F : ι → Label} {W : ι → Angular}
    (ak : AnalyticOnNhd ℝ K univ) (imm : ∀ z, Function.Injective (fderiv ℝ K z))
    (bound : ∀ x, ∃ r M : ℝ, 0 < r ∧ (∀ i, AnalyticOnNhd ℂ (W i) (ball (embedPoint x) r)) ∧
      (∀ i, ∀ z ∈ ball (embedPoint x) r, ‖W i z‖ ≤ M))
    (sl : ∀ i, slice (W i) = F i) (x : Plane) :
    Cauchy.UniformData (fun i => surfaceGrad K (F i)) x := by
  obtain ⟨r,M,pr,an,bd⟩ := bound x
  have a := Cauchy.uniform_partial pr an bd sl
    (gradient_analytic ak (F := Prod.fst) (fun _ _ => analyticAt_fst) imm x trivial) (1,0)
  have b := Cauchy.uniform_partial pr an bd sl
    (gradient_analytic ak (F := Prod.snd) (fun _ _ => analyticAt_snd) imm x trivial) (0,1)
  have eq := funext fun i => funext fun y => gradient_split K (F i) y
  rw [eq]
  exact a.add b

end PlasmaLean.Circular.CoilControl.Newton

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallTaylorRest

/-! # Material energy on a straight deformation path -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace


namespace WallPath

variable {V B : Space → Space} {D : Set Space}

private theorem magnetic_exact (b a : Space) (r d e j : ℝ) (hj : j ≠ 0)
    (h : j = 1 + r*d + r^2*e) :
    ‖b + r • a‖^2 / j =
      ‖b‖^2 + 2*r*⟪a,b⟫ - (j-1)*‖b‖^2 + r^2*(‖a - (d+r*e) • b‖^2/j) := by
  simp only [norm_add_sq_real,norm_sub_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,real_inner_comm b a]
  field_simp
  rw [h]
  ring

theorem material_zero (V B : Space → Space) (p γ : ℝ) (x : Space) :
    material V B p γ 0 x = ‖B x‖^2 + 2*p/(γ-1) := by
  simp [material]

theorem material_exact (V B : Space → Space) (p γ r : ℝ) (x : Space)
    (h : pathJac V r x ≠ 0) :
    material V B p γ r x = material V B p γ 0 x + 2*r*first V B p x +
      r^2*magRest V B p r x +
      2*(p*((pathJac V r x)^(1-γ)-1)/(γ-1)+p*(pathJac V r x-1)) := by
  rw [material_zero,material,magnetic_exact _ _ r _ (jacRest V r x) _ h
    (pathJac_eq V r x),magRest,first,total,real_inner_self_eq_norm_sq]
  have eq : pathJac V r x - 1 = r*fieldDiv V x + r^2*jacRest V r x := by
    rw [pathJac_eq,jacRest]; ring
  rw [eq]
  ring

theorem first_cont (cv : ContDiff ℝ 2 V) (cb : ContinuousOn B D) (p : ℝ) :
    ContinuousOn (first V B p) D :=
  ((((cv.continuous_fderiv (by norm_num)).continuousOn.clm_apply cb).inner cb).sub
    ((((cb.inner cb).div_const 2).add continuousOn_const).mul (div_smooth cv).continuous.continuousOn))

private theorem integrate_four (md : MeasurableSet D) (cp : IsCompact (closure D))
    {m a b c d : Space → ℝ} {s t : ℝ}
    (ca : ContinuousOn a (closure D)) (cb : ContinuousOn b (closure D))
    (cc : ContinuousOn c (closure D)) (cd : ContinuousOn d (closure D))
    (h : ∀ x ∈ D, m x = a x + s*b x + t*c x + 2*d x) :
    (∫ x in D, m x) = (∫ x in D, a x) + s*(∫ x in D, b x) +
      t*(∫ x in D, c x) + 2*(∫ x in D, d x) := by
  have im := (ca.integrableOn_compact (μ := volume) cp).mono_set (subset_closure (s := D))
  have i1 := ((cb.integrableOn_compact (μ := volume) cp).mono_set (subset_closure (s := D))).const_mul s
  have i2 := ((cc.integrableOn_compact (μ := volume) cp).mono_set (subset_closure (s := D))).const_mul t
  have i3 := ((cd.integrableOn_compact (μ := volume) cp).mono_set (subset_closure (s := D))).const_mul 2
  have j1 : Integrable (fun x => a x + s*b x) (volume.restrict D) := im.add i1
  have j2 : Integrable (fun x => a x + s*b x + t*c x) (volume.restrict D) := j1.add i2
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_add im i1,
    ← integral_add j1 i2,← integral_add j2 i3]
  exact setIntegral_congr_fun md (g := fun x => a x + s*b x + t*c x + 2*d x) h

private theorem ad_cont (cv : ContDiff ℝ 2 V) {r : ℝ} (pos : ∀ x ∈ D, 0 < pathJac V r x)
    (p γ : ℝ) :
    ContinuousOn (fun x => p*((pathJac V r x)^(1-γ)-1)/(γ-1)+p*(pathJac V r x-1)) D := by
  have cj : ContinuousOn (pathJac V r) D :=
    ((pathJac_smooth cv).continuous.comp ((continuous_const (y := r)).prodMk continuous_id)).continuousOn
  have pow := cj.rpow_const (p := 1-γ) (fun _ hx => Or.inl (pos _ hx).ne')
  exact ((continuousOn_const.mul (pow.sub continuousOn_const)).div_const _).add
    (continuousOn_const.mul (cj.sub continuousOn_const))

private theorem zero_cont (V : Space → Space) (cb : ContinuousOn B D) (p γ : ℝ) :
    ContinuousOn (material V B p γ 0) D := by
  rw [show material V B p γ 0 = (fun x => ‖B x‖^2 + 2*p/(γ-1)) from funext (material_zero V B p γ)]
  exact (cb.norm.pow 2).add continuousOn_const

private theorem fixed_rest {R : ℝ → Space → ℝ} {S : Set ℝ}
    (cc : ContinuousOn (Function.uncurry R) (S ×ˢ D)) {r : ℝ} (hr : r ∈ S) :
    ContinuousOn (R r) D := by
  have c : ContinuousOn (fun x : Space => (r,x)) D :=
    ((continuous_const (y := r)).prodMk continuous_id).continuousOn
  exact cc.comp c (fun _ hx => ⟨hr,hx⟩)

theorem rest_integral (cv : ContDiff ℝ 2 V) (cp : IsCompact (closure D))
    (md : MeasurableSet D) (cb : ContinuousOn B (closure D)) (p γ : ℝ) :
    ∀ᶠ r in 𝓝 (0:ℝ), (∫ x in D, material V B p γ r x) =
      (∫ x in D, material V B p γ 0 x) + 2*r*(∫ x in D, first V B p x) +
        r^2*(∫ x in D, magRest V B p r x) +
        2*(∫ x in D, p*((pathJac V r x)^(1-γ)-1)/(γ-1)+p*(pathJac V r x-1)) := by
  obtain ⟨s,ps,pos⟩ := pathJac_pos cv cp
  filter_upwards [closedBall_mem_nhds (0:ℝ) ps] with r hr
  have cm := zero_cont V cb p γ
  have cr := fixed_rest (rest_cont cv cb p pos) hr
  have ca := ad_cont cv (pos r hr) p γ
  exact integrate_four (m := material V B p γ r) md cp cm (first_cont cv cb p) cr ca (s := 2*r) (t := r^2)
    (fun x hx => material_exact V B p γ r x (pos r hr x (subset_closure hx)).ne')

end WallPath

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

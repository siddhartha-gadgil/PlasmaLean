/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphExteriorFlux
public import PlasmaLean.Design.CircularMovingGraphWeakResponse
public import PlasmaLean.Design.CircularMovingLoadRiesz

/-! # Eulerian weak response from the actual graph metric -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

private theorem reverse_curl (B V : Space → Space) (x : Space) :
    fieldCurl (fun y => cross (V y) (B y)) x =
      -fieldCurl (fun y => cross (B y) (V y)) x := by
  have e : (fun y => cross (V y) (B y)) = -(fun y => cross (B y) (V y)) := by
    funext y
    ext k
    fin_cases k <;> simp [cross,crossProduct] <;> ring
  rw [e]
  unfold fieldCurl
  rw [fderiv_neg]
  ext k
  fin_cases k <;> simp [curlOp] <;> ring

private theorem contraction_test (cb : ContDiff ℝ 2 B) (cv : ContDiff ℝ 2 V)
    (kv : HasCompactSupport V) : (fun y => ⟪B y,V y⟫) ∈ potentials := by
  refine ⟨cb.inner ℝ cv,kv.of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)⟩
  intro x hx
  contrapose hx
  simp only [Function.mem_support,not_ne_iff] at hx ⊢
  rw [hx,inner_zero_right]

theorem eulerian_weak (mu : MeasurableSet U) (cb : ContDiff ℝ 2 B)
    (cv : ContDiff ℝ 2 V) (kv : HasCompactSupport V)
    {L : Set Space} (cp : IsCompact L) (fix : ∀ x, x ∉ L → V x = 0)
    (vac : ∀ x ∈ U ∩ L, fieldCurl B x = 0 ∧ fieldDiv B x = 0)
    (w : gradientSpace U) (rate : ∀ v : gradientSpace U, ⟪w,v⟫ =
      -(∫ x in U, ⟪firstVariation V x (B x),v.val x⟫)) :
    ∃ z : gradientSpace U, (z.val =ᵐ[volume.restrict U]
      fun x => w.val x - gradient (fun y => ⟪B y,V y⟫) x) ∧
      ∀ v : gradientSpace U, ⟪z,v⟫ =
        ∫ x in U, ⟪fieldCurl (fun y => cross (V y) (B y)) x,v.val x⟫ := by
  let p : potentials := ⟨_,contraction_test cb cv kv⟩
  let a := testVector U p
  refine ⟨w - a,?_,?_⟩
  · change (w.val - a.val : ShellL2 U) =ᵐ[volume.restrict U] _
    filter_upwards [Lp.coeFn_sub w.val a.val,testVector_ae U p] with x h g
    rw [h,Pi.sub_apply]
    exact congrArg (w.val x - ·) g
  intro v
  let C := fun y => cross (V y) (B y)
  have cc : ContDiff ℝ 2 C := (crossBilinear.contDiff.comp cv).clm_apply cb
  have kc : HasCompactSupport C := by
    refine kv.of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    change crossBilinear (V x) _ = _
    rw [hx,map_zero]
    rfl
  have m := curl_L2 cc kc U
  have int : Integrable (fun x => ⟪fieldCurl C x,v.val x⟫) (volume.restrict U) := by
    apply (L2.integrable_inner (𝕜 := ℝ) (m.toLp _) v.val).congr
    filter_upwards [m.coeFn_toLp] with x hx
    rw [hx]
  rw [inner_sub_left,rate,sub_eq_iff_eq_add]
  change _ = (∫ x in U, ⟪fieldCurl C x,v.val x⟫) + ⟪a.val,v.val⟫
  rw [L2.inner_def,← integral_add int (L2.integrable_inner a.val v.val),← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem mu,testVector_ae U p] with x hx h
  have eq : firstVariation V x (B x) + gradient (fun y => ⟪B y,V y⟫) x =
      fieldCurl (fun y => cross (B y) (V y)) x := by
    by_cases hL : x ∈ L
    · exact eulerian_curl (cb.differentiable (by norm_num) x)
        (cv.differentiable (by norm_num) x) (vac x ⟨hx,hL⟩).1 (vac x ⟨hx,hL⟩).2
    have nv : V =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [cp.isClosed.isOpen_compl.mem_nhds hL] with y hy
      exact fix y hy
    have ng : (fun y => ⟪B y,V y⟫) =ᶠ[𝓝 x] (fun _ => 0) :=
      nv.mono fun y hy => by simp [hy]
    have nc : (fun y => cross (B y) (V y)) =ᶠ[𝓝 x] (fun _ => 0) :=
      nv.mono fun y hy => by
        change crossBilinear _ (V y) = _
        rw [hy,map_zero]
    simp [firstVariation,fieldDiv,divOp,fieldCurl,curlOp,_root_.gradient,
      nv.fderiv_eq,ng.fderiv_eq,nc.fderiv_eq]
    ext j
    fin_cases j <;> simp
  change a.val x = gradient (fun y => ⟪B y,V y⟫) x at h
  unfold C
  rw [h,reverse_curl,← eq,inner_neg_left,inner_add_left]
  ring

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

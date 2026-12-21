/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyExtension
public import PlasmaLean.Design.CircularUniformCauchyReal


/-! # Uniform propagation of the vacuum equations on a fixed graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Cauchy

open Filter Topology Fields

open Metric Set PolynomialField Vacuum Design.RationalStellarator
open Harmonic Axis Control

variable {ι : Type*}

theorem uniform_vertical {W : ι → Space → ℝ} {h : Plane → ℝ} {x : Plane}
    (ch : ContinuousAt h x) (zero : ∀ᶠ y in 𝓝 x, ∀ i, W i (face h y) = 0)
    (dv : ∀ᶠ p in 𝓝 (face h x), ∀ i, DifferentiableAt ℝ (W i) p ∧ fderiv ℝ (W i) p (coordVec 2) = 0) :
    ∀ᶠ p in 𝓝 (face h x), ∀ i, W i p = 0 := by
  obtain ⟨r,pr,sub⟩ := Metric.mem_nhds_iff.mp dv
  have c : Tendsto horizontal (𝓝 (face h x)) (𝓝 x) := horizontal.continuous.tendsto _
  have d : ContinuousAt (fun p => (flatten h p).2) (face h x) :=
    (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).continuous.continuousAt.sub (ch.tendsto.comp c)
  have cf : ContinuousAt (fun p => face h (horizontal p)) (face h x) := by
    have eq : (fun p => face h (horizontal p)) =
        fun p => p - (flatten h p).2 • coordVec 2 :=
      funext fun p => (eq_sub_iff_add_eq.mpr (face_split p h).symm)
    rw [eq]
    exact continuousAt_id.sub (d.smul continuousAt_const)
  filter_upwards [c.eventually zero,ball_mem_nhds (face h x) pr,
    cf.tendsto.eventually (ball_mem_nhds _ pr)] with p hz hp hq i
  let q := face h (horizontal p)
  let f := fun t : ℝ => W i (q + t • (p-q))
  have df (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f 0 t := by
    have mem := (convex_ball (face h x) r).add_smul_sub_mem hq hp ht
    obtain ⟨dw,ew⟩ := sub mem i
    have line : HasDerivAt (fun u : ℝ => q + u • (p-q)) (p-q) t := by
      simpa using ((hasDerivAt_id' t).smul_const (p-q)).const_add q
    have v : p-q = (flatten h p).2 • coordVec 2 :=
      sub_eq_iff_eq_add'.mpr (face_split p h)
    have eq : fderiv ℝ (W i) (q+t • (p-q)) (p-q) = 0 := by
      exact (congrArg (fderiv ℝ (W i) (q+t • (p-q))) v).trans
        ((map_smul _ _ _).trans (by rw [ew,smul_zero]))
    rw [← eq]
    exact dw.hasFDerivAt.comp_hasDerivAt _ line
  obtain ⟨t,ht,e⟩ := exists_deriv_eq_slope f zero_lt_one
    (fun t ht => (df t ht).continuousAt.continuousWithinAt)
    (fun t ht => (df t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  rw [(df t (Ioo_subset_Icc_self ht)).deriv] at e
  simpa [f,q,hz] using e.symm

open Vacuum

theorem uniform_vacuum {h : Plane → ℝ} {B : ι → Space → Space} {x : Plane}
    (ch : ContinuousAt h x)
    (sm : ∀ᶠ p in 𝓝 (face h x), ∀ i, ContDiffAt ℝ 2 (B i) p ∧
      fieldDiv (B i) p = 0 ∧ transverse (B i) p)
    (zero : ∀ᶠ y in 𝓝 x, ∀ i, curlZ (B i) (face h y) = 0) :
    ∃ Ω, IsOpen Ω ∧ face h x ∈ Ω ∧ ∀ i, VacuumField Ω (B i) := by
  have dv : ∀ᶠ p in 𝓝 (face h x), ∀ k, DifferentiableAt ℝ (curlZ (B k)) p ∧
      fderiv ℝ (curlZ (B k)) p (coordVec 2) = 0 := by
    filter_upwards [sm,sm.eventually_nhds] with p all around k
    have hp := all k
    refine ⟨?_,propagate_curl hp.1 (around.mono fun _ a => (a k).2.2)⟩
    have d := (hp.1.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      one_ne_zero
    have dd (i j : Fin 3) : DifferentiableAt ℝ (fun y => fderiv ℝ (B k) y (coordVec i) j) p :=
      (EuclideanSpace.proj j : Space →L[ℝ] ℝ).differentiableAt.comp p
        ((ContinuousLinearMap.apply ℝ Space (coordVec i)).differentiableAt.comp p d)
    exact (dd 0 1).sub (dd 1 0)
  obtain ⟨Ω,sub,op,mem⟩ := _root_.mem_nhds_iff.mp (sm.and (uniform_vertical (W := fun k => curlZ (B k)) ch zero dv))
  refine ⟨Ω,op,mem,fun k => ⟨op,fun p hp => ((sub hp).1 k).1.contDiffWithinAt,fun _ hp => ((sub hp).1 k).2.1,?_⟩⟩
  intro p hp
  obtain ⟨a,b⟩ := ((sub hp).1 k).2.2
  have c := sub_eq_zero.mp ((sub hp).2 k)
  apply (curlOp_eq_zero_iff _).mpr
  intro i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact a | exact b | exact c | exact a.symm | exact b.symm | exact c.symm


end PlasmaLean.Circular.Construction.Flow.Cauchy

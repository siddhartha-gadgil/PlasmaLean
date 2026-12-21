/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyGraph


/-! # Constancy along vertical segments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Cauchy

open Filter Topology Fields

open Metric Set PolynomialField Vacuum Design.RationalStellarator
open Harmonic Axis Control

theorem vertical_constant {W : Space → ℝ} {h : Plane → ℝ} {x : Plane}
    (ch : ContinuousAt h x) (zero : ∀ᶠ y in 𝓝 x, W (face h y) = 0)
    (dv : ∀ᶠ p in 𝓝 (face h x), DifferentiableAt ℝ W p ∧ fderiv ℝ W p (coordVec 2) = 0) :
    ∀ᶠ p in 𝓝 (face h x), W p = 0 := by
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
    cf.tendsto.eventually (ball_mem_nhds _ pr)] with p hz hp hq
  let q := face h (horizontal p)
  let f := fun t : ℝ => W (q + t • (p-q))
  have df (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f 0 t := by
    have mem := (convex_ball (face h x) r).add_smul_sub_mem hq hp ht
    obtain ⟨dw,ew⟩ := sub mem
    have line : HasDerivAt (fun u : ℝ => q + u • (p-q)) (p-q) t := by
      simpa using ((hasDerivAt_id' t).smul_const (p-q)).const_add q
    have v : p-q = (flatten h p).2 • coordVec 2 :=
      sub_eq_iff_eq_add'.mpr (face_split p h)
    have eq : fderiv ℝ W (q+t • (p-q)) (p-q) = 0 := by
      exact (congrArg (fderiv ℝ W (q+t • (p-q))) v).trans
        ((map_smul _ _ _).trans (by rw [ew,smul_zero]))
    rw [← eq]
    exact dw.hasFDerivAt.comp_hasDerivAt _ line
  obtain ⟨t,ht,e⟩ := exists_deriv_eq_slope f zero_lt_one
    (fun t ht => (df t ht).continuousAt.continuousWithinAt)
    (fun t ht => (df t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  rw [(df t (Ioo_subset_Icc_self ht)).deriv] at e
  simpa [f,q,hz] using e.symm

end PlasmaLean.Circular.Construction.Flow.Cauchy

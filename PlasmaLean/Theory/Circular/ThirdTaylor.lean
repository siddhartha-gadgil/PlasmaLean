/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.SecondOrbit

/-! # Uniform cubic Taylor expansion along a polynomial trial trajectory -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.SecondFlow
open Set Filter
open scoped Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem local_third {f : E → F} {S : Set E} (compact : IsCompact S)
    (smooth : ∀ z ∈ S, ContDiffAt ℝ 3 f z) (zero : ∀ z ∈ S, f z = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, ∀ x : E, ‖x‖ < δ →
      ‖f (z+x) - fderiv ℝ f z x - (1/2:ℝ) • fderiv ℝ (fderiv ℝ f) z x x -
        (1/6:ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z x x x‖ ≤ η * ‖x‖^3 := by
  obtain ⟨δ,hδ,h⟩ := local_bound_general (f := fderiv ℝ f) compact
    (fun z hz => (smooth z hz).fderiv_right (by norm_num)) hη
  let U := {p : E × E | ContDiffAt ℝ 3 f (p.1+p.2)}
  have hu : S ×ˢ {(0:E)} ⊆ interior U := by
    rintro ⟨z,x⟩ ⟨hz,hx⟩
    change x = 0 at hx
    subst x
    apply mem_interior_iff_mem_nhds.mpr
    have c : ContinuousAt (fun p : E × E => p.1 + p.2) (z,0) := by fun_prop
    have h0 : ContDiffAt ℝ 3 f (z+0) := by simpa using smooth z hz
    exact c.tendsto.eventually (h0.eventually (by simp))
  obtain ⟨u,v,_,hv,h1,h2,h3⟩ := generalized_tube_lemma compact isCompact_singleton
    isOpen_interior hu
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (h2 (mem_singleton _)))
  refine ⟨min δ r,lt_min hδ hr,?_⟩
  intro z hz x hx
  let A := fderiv ℝ f z
  let B := fderiv ℝ (fderiv ℝ f) z
  let D := fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z
  let path := fun t : ℝ => z+t • x
  let rem := fun t : ℝ => f (path t) - t • A x - ((1/2:ℝ)*t*t) • B x x -
    ((1/6:ℝ)*t*t*t) • D x x x
  let dr := fun t => fderiv ℝ f (path t) x - A x - t • B x x - ((1/2:ℝ)*t*t) • D x x x
  have tx (t : ℝ) (ht : t ∈ Icc 0 1) : ‖t • x‖ ≤ ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have der (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt rem (dr t) t := by
    have hp : t • x ∈ Metric.ball (0:E) r := by
      simpa [Metric.mem_ball] using (tx t ht).trans_lt (lt_min_iff.mp hx).2
    have sm : ContDiffAt ℝ 3 f (path t) :=
      interior_subset (h3 (show (z,t • x) ∈ u ×ˢ v from ⟨h1 hz,hb hp⟩))
    have dp : HasDerivAt path x t := by
      simpa [path] using ((hasDerivAt_id' t).smul_const x).const_add z
    have ds : HasDerivAt (fun y : ℝ => (1/6:ℝ)*y*y*y) ((1/2:ℝ)*t*t) t := by
      convert (((hasDerivAt_id' t).const_mul (1/6:ℝ)).mul (hasDerivAt_id' t)).mul
        (hasDerivAt_id' t) using 1
      simp only [Pi.mul_apply]
      ring
    have db : HasDerivAt (fun y : ℝ => (1/2:ℝ)*y*y) t t := by
      convert ((hasDerivAt_id' t).const_mul (1/2:ℝ)).mul (hasDerivAt_id' t) using 1
      ring
    have dt := (hasDerivAt_id' t).smul_const (A x)
    rw [one_smul] at dt
    exact (((((sm.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt t dp).sub
      dt).sub (db.smul_const _)).sub (ds.smul_const _)
  have bound (t : ℝ) (ht : t ∈ Icc 0 1) : ‖dr t‖ ≤ η * ‖x‖^3 := by
    have he := h z hz (t • x) ((tx t ht).trans_lt (lt_min_iff.mp hx).1)
    have hh : ‖fderiv ℝ f (path t) - A - t • B x - ((1/2:ℝ)*t*t) • D x x‖ ≤ η * ‖x‖^2 := by
      simp only [map_smul,smul_apply,smul_smul] at he
      rw [mul_assoc]
      exact he.trans (by gcongr; exact tx t ht)
    rw [pow_succ,← mul_assoc]
    exact ((fderiv ℝ f (path t) - A - t • B x - ((1/2:ℝ)*t*t) • D x x).le_of_opNorm_le hh x)
  have ht := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t h => (der t h).hasDerivWithinAt) bound (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  simpa [rem,A,B,D,path,zero z hz] using ht

end PlasmaLean.Circular.SecondFlow

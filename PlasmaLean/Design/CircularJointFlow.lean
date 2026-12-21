/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStableConstruction

/-! # Smooth dependence on both launch and observation angle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} (g : Flow p π) (hh : IsHarmonic p) (hp : Seed.Fits p) {t : ℝ}

include hh hp in
theorem joint_smooth_on {T : ℝ} (g : Flow p T) (ht : t ∈ Ioo (-T) T) (n : ℕ) :
    ContDiffAt ℝ n (fun x : ℝ × Plane => g.u x.2 x.1) (t,0) := by
  let X := fun (y : ℝ × Plane) (u : ℝ) => (y.1, g.u y.2 (u*(t+y.1)))
  let F := fun (u : ℝ) (y : ℝ × Plane) =>
    ((0:ℝ), (t+y.1) • speed p (u*(t+y.1)) y.2)
  have mem : ∀ᶠ y : ℝ × Plane in 𝓝 0, ∀ u ∈ Icc (-1:ℝ) 1, u*(t+y.1) ∈ Icc (-T) T := by
    have ht' : ∀ᶠ y : ℝ × Plane in 𝓝 0, t+y.1 ∈ Ioo (-T) T :=
      (show ContinuousAt (fun y : ℝ × Plane => t+y.1) 0 by fun_prop).eventually
        (isOpen_Ioo.mem_nhds (by simpa using ht))
    filter_upwards [ht'] with y hy u hu
    rw [mem_Icc,← abs_le,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hu)).trans (abs_lt.mpr hy).le
  have endpt : ContDiffAt ℝ n (fun y => X y 1) 0 := by
    apply FlowVariation.smooth_endpoint n (T := 1) (F := F) zero_le_one
    · intro u _ m
      let a := fun z : ℝ × (ℝ × Plane) => (z.1*(t+z.2.1),z.2.2)
      have h : ContDiffAt ℝ m (Function.uncurry (speed p)) (a (u,0)) :=
        speed_smooth hh hp _ m
      exact contDiffAt_const.prodMk ((by fun_prop : ContDiffAt ℝ m
        (fun z : ℝ × (ℝ × Plane) => t+z.2.1) (u,0)).smul
          (h.comp (u,0) (by unfold a; fun_prop)))
    · filter_upwards [mem,continuous_snd.continuousAt.eventually g.solution] with y hy h
      refine ⟨by simp [X,h.1],?_⟩
      intro u hu
      have d := (h.2 _ (hy u hu)).1.scomp u ((hasDerivAt_id' u).mul_const (t+y.1))
      simpa only [one_mul, X,F,Function.comp_def] using (hasDerivAt_const u y.1).prodMk d
    · intro δ hd
      have sm : ∀ᶠ y : ℝ × Plane in 𝓝 0, ‖y.1‖ < δ :=
        continuous_fst.norm.continuousAt.eventually (gt_mem_nhds (by simpa using hd))
      filter_upwards [mem, sm, continuous_snd.continuousAt.eventually (g.small hh hp δ hd)]
        with y hy sy h u hu
      exact max_lt sy (h _ (hy u hu))
  let tr := fun x : ℝ × Plane => (x.1-t,x.2)
  have ct : ContDiffAt ℝ n tr (t,0) := by unfold tr; fun_prop
  have ce : ContDiffAt ℝ n (fun y => X y 1) (tr (t,0)) := by simpa [tr] using! endpt
  simpa [Function.comp_def,tr,X] using (ce.comp _ ct).snd

include hh hp in
theorem joint_smooth (ht : t ∈ Ioo (-π) π) (n : ℕ) :
    ContDiffAt ℝ n (fun x : ℝ × Plane => g.u x.2 x.1) (t,0) :=
  g.joint_smooth_on hh hp ht n

include hh hp in
theorem strength_smooth (ht : t ∈ Ioo (-π) π) (n : ℕ) :
    ContDiffAt ℝ n (fun x : ℝ × Plane => g.strength x.2.1 x.2.2 1 x.1) (t,0) := by
  have h := Ioo_subset_Icc_self ht
  have hs := (g.base hp 0 0 t h).1
  rw [strength,g.ray_zero _ _ _ h] at hs
  have nz : field p (t,0) ≠ 0 := norm_pos_iff.mp (by rw [hs]; linarith [cos_le_one t])
  have a := (field_axis_regular p t n).norm ℝ nz
  let f := fun x : ℝ × Plane => (x.1,g.u x.2 x.1)
  have cf : ContDiffAt ℝ n f (t,0) := contDiffAt_fst.prodMk (g.joint_smooth hh hp ht n)
  rw [show (t,(0:Plane)) = f (t,0) by simp [f,g.zero t h]] at a
  simpa [strength,ray,f,Function.comp_def] using a.comp _ cf

include hh hp in
theorem length_smooth (ht : t ∈ Ioo (-π) π) (n : ℕ) :
    ContDiffAt ℝ n (fun x : ℝ × Plane => g.length x.2.1 x.2.2 1 x.1) (t,0) := by
  have h := Ioo_subset_Icc_self ht
  have hs := (g.base hp 0 0 t h).2
  rw [length,g.ray_zero _ _ _ h] at hs
  have nz : arc p (t,0) ≠ 0 := norm_pos_iff.mp (by rw [hs]; norm_num)
  have c : ContDiffAt ℝ n (arc p) (t,0) := by
    have d := speed_smooth hh hp t n
    unfold arc tangent circle
    exact ContDiffAt.add (ContDiffAt.add (by fun_prop) (d.fst.smul (by fun_prop)))
      (d.snd.smul contDiffAt_const)
  have a := c.norm ℝ nz
  let f := fun x : ℝ × Plane => (x.1,g.u x.2 x.1)
  have cf : ContDiffAt ℝ n f (t,0) := contDiffAt_fst.prodMk (g.joint_smooth hh hp ht n)
  rw [show (t,(0:Plane)) = f (t,0) by simp [f,g.zero t h]] at a
  simpa [length,ray,f,Function.comp_def] using a.comp _ cf

end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBundleGeometry
public import PlasmaLean.Design.CircularWirePlane

/-! # The winding cross-section lies in the specified metric tube -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Fields Real

variable {u v : Space}

theorem bundle_normal (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : inner ℝ u v = 0) :
    ‖cross u v‖ = 1 ∧ inner ℝ u (cross u v) = 0 ∧ inner ℝ v (cross u v) = 0 := by
  have h : inner ℝ (cross u v) (cross u v) =
      inner ℝ u u * inner ℝ v v - inner ℝ u v ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    hu,hv,ho] at h
  refine ⟨by nlinarith [norm_nonneg (cross u v)],?_,?_⟩ <;>
    simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three] <;> ring

theorem bundle_near (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : inner ℝ u v = 0)
    (y : Space) (R : ℝ) (p : DiskPoint) (t : ℝ) :
    dist (bundlePath y u v (cross u v) R p t) (ringPath y u v R t) = ‖p‖ := by
  obtain ⟨hn,ha,hb⟩ := bundle_normal hu hv ho
  let z := cos t • u + sin t • v
  have hz : ‖z‖ = 1 := by
    simpa [ringPath,z] using ring_radius hu hv ho one_pos y t
  have h : inner ℝ z (cross u v) = 0 := by
    simp [z,inner_add_left,real_inner_smul_left,ha,hb]
  have eq : bundlePath y u v (cross u v) R p t - ringPath y u v R t =
      p 0 • z + p 1 • cross u v := by
    unfold bundlePath ringPath z
    rw [add_smul]
    abel
  rw [dist_eq_norm,eq]
  have e : ‖p 0 • z + p 1 • cross u v‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,h,norm_smul,
      norm_smul,hz,hn,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

end PlasmaLean.Circular.CoilControl

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBundleResponse

/-! # Cylindrical Jacobian in an arbitrary orthonormal mounting -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Mount
open Fields Real

variable (m : Mount) (p : DiskPoint) (t : ℝ)

theorem radial_partial :
    HasDerivAt (fun s : ℝ => m.path (p + s • EuclideanSpace.single 0 (1 : ℝ)) t)
      (cos t • m.u + sin t • m.v) 0 := by
  let z := cos t • m.u + sin t • m.v
  have e : (fun s : ℝ => m.path (p + s • EuclideanSpace.single 0 (1 : ℝ)) t) =
      fun s : ℝ => m.path p t + s • z := by
    funext s
    simp [path,bundlePath,ringPath,z,add_smul]
    abel
  rw [e]
  simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const z).const_add (m.path p t))

theorem axial_partial :
    HasDerivAt (fun s : ℝ => m.path (p + s • EuclideanSpace.single 1 (1 : ℝ)) t)
      (cross m.u m.v) 0 := by
  have e : (fun s : ℝ => m.path (p + s • EuclideanSpace.single 1 (1 : ℝ)) t) =
      fun s : ℝ => m.path p t + s • cross m.u m.v := by
    funext s
    simp [path,bundlePath,ringPath,add_smul]
    abel
  rw [e]
  simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (cross m.u m.v)).const_add (m.path p t))

theorem jacobian :
    inner ℝ (cross (cos t • m.u + sin t • m.v) (deriv (m.path p) t))
      (cross m.u m.v) = m.R + p 0 := by
  have e : cross (cos t • m.u + sin t • m.v) ((-sin t) • m.u + cos t • m.v) =
      cross m.u m.v := by
    ext i
    fin_cases i <;> simp [cross,crossProduct] <;> ring_nf <;>
      rw [show cos t ^ 2 = 1 - sin t ^ 2 by linarith [sin_sq_add_cos_sq t]] <;> ring
  rw [path,bundlePath,ring_deriv,← crossBilinear_apply,map_smul,crossBilinear_apply,
    e,real_inner_smul_left,real_inner_self_eq_norm_sq,(bundle_normal m.hu m.hv m.ort).1]
  simp

end PlasmaLean.Circular.CoilControl.Mount

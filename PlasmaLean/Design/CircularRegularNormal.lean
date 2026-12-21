/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCellContact

/-! # The normal associated to a regular defining function -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Lorentz

open Matrix

/-- The coordinate gradient, without normalization to unit length. -/
def normal (r : Vec3 → ℝ) (y : Vec3) : Vec3 :=
  fun i => fderiv ℝ r y (Pi.single i 1)

theorem normal_c1 {r : Vec3 → ℝ} {x : Vec3} (h : ContDiffAt ℝ 2 r x) :
    ContDiffAt ℝ 1 (normal r) x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ r) x := h.fderiv_right (by norm_num)
  exact contDiffAt_pi.mpr fun i => hd.clm_apply (g := fun _ => Pi.single i 1) contDiffAt_const

theorem normal_dot (r : Vec3 → ℝ) (x w : Vec3) :
    w ⬝ᵥ normal r x = fderiv ℝ r x w := by
  have decomp : (∑ i, w i • (Pi.single i (1 : ℝ) : Vec3)) = w := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← decomp, map_sum]
  simp [dotProduct, normal]

end PlasmaLean.Circular.Lorentz

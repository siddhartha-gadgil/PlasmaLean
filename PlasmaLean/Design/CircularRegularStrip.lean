/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStripPatch
public import PlasmaLean.Design.CircularUniformStrip
public import PlasmaLean.Design.CircularRegularNormal

/-! # Uniform collar from regularity on the boundary -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Lorentz

open Set Filter MeasureTheory Matrix Topology

/-- No signed distance or a priori collar width is needed. -/
theorem regular_strip {r : Vec3 → ℝ} {B : Vec3 → Vec3}
    (cr : Continuous r) (hk : IsCompact {y | 0 ≤ r y})
    (hr : ∀ y, r y = 0 → ContDiffAt ℝ 2 r y)
    (reg : ∀ y, r y = 0 → fderiv ℝ r y ≠ 0)
    (cb : ∀ y, r y = 0 → ContinuousAt B y)
    (nz : ∀ y, r y = 0 → B y ⬝ᵥ B y ≠ 0) :
    ∃ w K C : ℝ, 0 < w ∧ 0 < K ∧
      (∀ y, r y ∈ Icc 0 w → ContDiffAt ℝ 2 r y ∧ B y ⬝ᵥ B y ≠ 0) ∧
      (∀ y, r y ∈ Icc 0 w → ∃ z, r z = 0 ∧ dist y z ≤ K*r y) ∧
      ∀ h : ℝ, 0 < h → h ≤ w → volume.real (r ⁻¹' Icc 0 h) ≤ C*h := by
  apply uniform_strip cr hk
  intro x hx
  apply strip_patch hx ((hr x hx).of_le (by norm_num)) (reg x hx)
  have c : ContinuousAt (fun y => B y ⬝ᵥ B y) x := by
    have b := continuousAt_pi.mp (cb x hx)
    simp only [dotProduct, Fin.sum_univ_three]
    exact (((b 0).mul (b 0)).add ((b 1).mul (b 1))).add ((b 2).mul (b 2))
  exact ((hr x hx).eventually (by norm_num)).and (c.eventually_ne (nz x hx))

end PlasmaLean.Circular.Lorentz

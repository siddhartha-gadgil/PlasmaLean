/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallScaleCost
public import PlasmaLean.Design.CircularWallProjectionLimit
public import PlasmaLean.Design.CircularWallPushInverse

/-! # Two-sided distortion of the vacuum minimum under smooth changes of domain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

def StretchBound (Φ : Space ≃ₜ Space) (D : Set Space) (K : ℝ) :=
  ∀ x ∈ D, ∀ w : Space, ‖fderiv ℝ Φ x w‖^2 ≤ K * |(fderiv ℝ Φ x).det| * ‖w‖^2

theorem cost_bounds {D : Set Space} (cp : IsCompact D) {Φ : Space ≃ₜ Space}
    (reg : ContDiff ℝ 2 Φ) (inv : ContDiff ℝ 2 Φ.symm)
    {K : ℝ} (up : StretchBound Φ D K) (lo : StretchBound Φ.symm (Φ '' D) K)
    {B : Space → Space} {e : ℝ} (m : MomentCost (Φ '' D) B e)
    {s : ℝ} (ns : s ≠ 0) {b v : ShellL2 D} (pr : ShellProjection D b v)
    (eq : ⇑b =ᵐ[volume.restrict D] s⁻¹ • pushField Φ.symm B) :
    ‖v‖^2 ≤ K * (e/s^2) ∧ e/s^2 ≤ K * ‖v‖^2 := by
  have h := pr.cost cp eq
  have q := m.scale (inv_ne_zero ns)
  rw [inv_pow,← div_eq_inv_mul] at q
  have a : ContDiff ℝ 1 Φ := reg.of_le (by norm_num)
  have c : ContDiff ℝ 1 Φ.symm := inv.of_le (by norm_num)
  have scale (Ψ : Space ≃ₜ Space) (F : Space → Space) :
      pushField Ψ (s⁻¹ • F) = s⁻¹ • pushField Ψ F := by
    funext x
    simp only [pushField,Pi.smul_apply,map_smul]
    exact smul_comm _ _ _
  constructor
  · exact q.transport h (cp.image Φ.continuous) Φ.symm (by rw [image_image]; simp) inv
      (fun x _ => homeo_nz Φ.symm c a x) (by rw [scale]; exact fun _ _ => rfl) lo
  · apply h.transport q cp Φ rfl reg (fun x _ => homeo_nz Φ a c x) _ up
    have e : pushField Φ (pushField Φ.symm B) = B := push_inverse Φ.symm c a B
    rw [scale,e]
    exact fun _ _ => rfl

end Persist

end PlasmaLean.Circular.Construction.Flow

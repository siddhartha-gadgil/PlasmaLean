/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorTori
import all PlasmaLean.Design.CircularPhysicalAngle

/-! # Stability of the physical poloidal angle under small perturbations -/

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


theorem transfer_polar {U V R z Θ : ℝ → ℝ → ℝ} {B : Space → Space} {ι : ℝ}
    (tor : FieldTorus B R z ι) (ref : PoloidalAngle U V (fun _ => 1) (fun _ => 0) Θ)
    (good : ∀ x y, 0 < (R x y-1)*(U x y-1)+z x y*V x y) :
    ∃ A, PoloidalAngle R z (fun _ => 1) (fun _ => 0) A := by
  let g : Plane → ℂ := fun p => ⟨R p.1 p.2-1,z p.1 p.2⟩
  have cg : Continuous g := Complex.continuous_ofReal.comp (tor.continuous_R.sub continuous_const)
    |>.add ((Complex.continuous_ofReal.comp tor.continuous_z).mul continuous_const)
    |>.congr (fun p => Complex.re_add_im (g p))
  have ne (p) : g p ≠ 0 := by
    intro e
    have h := good p.1 p.2
    change 0 < (g p).re * _ + (g p).im * _ at h
    simp [e] at h
  obtain ⟨A,ca,polar⟩ := exists_angle_lift cg ne
  have coord (x φ : ℝ) :
      R x φ - 1 = ‖g (x,φ)‖ * cos (A (x,φ)) ∧
      z x φ = ‖g (x,φ)‖ * sin (A (x,φ)) := by
    have e := polar (x,φ)
    rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin] at e
    constructor
    · simpa [-Complex.ofReal_cos,-Complex.ofReal_sin] using congrArg Complex.re e
    · simpa [-Complex.ofReal_cos,-Complex.ofReal_sin] using congrArg Complex.im e
  have pos (x y) : 0 < 1*cos (A (x,y) - Θ x y) := by
    obtain ⟨r,pr,a,b⟩ := ref.polar x y
    rw [sub_zero] at b
    have h := good x y
    rw [(coord x y).1,(coord x y).2,a,b] at h
    apply pos_of_mul_pos_right _ (mul_nonneg (norm_nonneg (g (x,y))) pr.le)
    rw [cos_sub]
    linarith
  obtain ⟨n,shift⟩ := exists_int_shift ca ne polar (2*π,0)
    (by rintro ⟨x,y⟩; simp [g,tor.per_θ_R,tor.per_θ_z])
  obtain ⟨k,tor'⟩ := exists_int_shift ca ne polar (0,2*π)
    (by rintro ⟨x,y⟩; simp [g,tor.per_φ_R,tor.per_φ_z])
  have ct := ref.continuous
  have h : Continuous (fun p : Plane => A p - Θ p.1 p.2) := ca.sub ct
  have dn : n-1 = 0 := by
    apply zero_degree (F := fun t => A (t,0) - Θ t 0) (s := 1)
      (h.comp (continuous_id.prodMk continuous_const)) _ (fun t => pos t 0)
    have e := shift (0,0)
    have u := ref.wind_θ 0 0
    simp at e u
    rw [e,u]
    push_cast
    ring
  have dk : k = 0 := by
    apply zero_degree (F := fun t => A (0,t) - Θ 0 t) (s := 1)
      (h.comp (continuous_const.prodMk continuous_id)) _ (fun t => pos 0 t)
    have e := tor' (0,0)
    have u := ref.wind_φ 0 0
    simp at e u
    rw [e,u]
    ring
  refine ⟨fun x y => A (x,y),PoloidalAngle.ofConst ca ?_ ?_ ?_⟩
  · intro x y
    exact ⟨_,norm_pos_iff.mpr (ne (x,y)),(coord x y).1,by simpa using (coord x y).2⟩
  · intro x y
    simpa [sub_eq_zero.mp dn] using shift (x,y)
  · intro x y
    simpa [dk] using tor' (x,y)

end Persist
end PlasmaLean.Circular.Construction.Flow

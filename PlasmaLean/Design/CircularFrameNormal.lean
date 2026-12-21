/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFrameArea

/-! # Normal column error from the tangent error and the transported inverse density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

def transverse (u : Angles) (q : ℂ) : Angles := (0,q/u.1)

theorem transverse_bound {M : ℝ} {u : Angles} {q : ℂ}
    (bq : ‖q‖ ≤ M) (iu : ‖u.1⁻¹‖ ≤ M) : ‖transverse u q‖ ≤ M^2 := by
  simp only [transverse,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  rw [div_eq_mul_inv,norm_mul,sq]
  exact mul_le_mul bq iu (norm_nonneg _) ((norm_nonneg _).trans bq)

theorem normal_error {u v : Angles} {q r : ℂ} {D : Angles →L[ℂ] Angles}
    {M δ : ℝ} (hm : 1 ≤ M) (hu : u.1 ≠ 0) (hv : v.1 ≠ 0)
    (bq : ‖q‖ ≤ M) (iu : ‖u.1⁻¹‖ ≤ M) (iv : ‖v.1⁻¹‖ ≤ M) (bd : ‖D‖ ≤ M)
    (err : ‖D u - v‖ ≤ δ) (flux : ‖D.det * q - r‖ ≤ M * δ) :
    let n := D (transverse u q)
    ‖n - (n.1/v.1) • v - transverse v r‖ ≤ 3*M^4*δ := by
  intro n
  have pm : 0 ≤ M := by linarith
  have pd := (norm_nonneg _).trans err
  have bn : ‖n‖ ≤ M^3 := by
    rw [pow_succ',show n = D (transverse u q) from rfl]
    exact (D.le_opNorm _).trans
      (mul_le_mul bd (transverse_bound bq iu) (norm_nonneg _) pm)
  have eq : area (D u) n = D.det * q := by
    rw [show n = D (transverse u q) from rfl,area_det]
    simp [area,transverse,mul_div_cancel₀ _ hu]
  have eh : ‖area (D u-v) n‖ ≤ 2 * δ * M^3 :=
    (area_bound _ _).trans (by gcongr)
  rw [transverse,column_identity (D u) v n _ hv,eq,mul_div_cancel₀ _ hv,
    Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),div_eq_mul_inv,norm_mul]
  refine (mul_le_mul ((norm_sub_le _ _).trans (add_le_add flux eh)) iv
    (norm_nonneg _) (by positivity)).trans ?_
  have le : M ≤ M^3 := le_self_pow₀ hm (by norm_num)
  calc
    _ ≤ (M^3 * δ + 2*δ*M^3)*M := by gcongr
    _ = _ := by ring

end RotationSeries

end PlasmaLean.Circular.Construction.Flow

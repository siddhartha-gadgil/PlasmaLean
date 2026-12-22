/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTranslatedPair
public import PlasmaLean.Design.CircularFrameColumns

/-! # Cancellation of constant translations in a canonical area frame -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem translation_column {v : Angles} (h : v.1 ≠ 0) (c d : ℂ) :
    basis v 1 (c*v.1⁻¹,d*v.1+c*(-v.2)) = (c,d) := by
  have e := basis_components h (one_ne_zero : (1:ℂ) ≠ 0) (c,d)
  rw [← e]
  congr 1
  unfold components
  apply Prod.ext <;> simp <;> field_simp; ring

theorem FrameStep.translated_remainder {P : Angles → Angles} {X : ℂ → Angles}
    {A D : ℂ → Angles →L[ℂ] Angles} {f g T ξ η : ℂ → ℂ} {Ω w C U V J : ℝ}
    (h : FrameStep P X A D f g T Ω w C) {z : ℂ} (hz : |z.im| < w)
    (bx : ‖ξ z‖ ≤ U) (by' : ‖η z‖ ≤ V)
    (c d i j k : ℂ) (column : A (z+Ω) (c*i,d*j+c*k) = (c,d))
    (dx : ξ (z+Ω) - ξ z = f z + T z*η z + c*i) (dy : η (z+Ω) - η z = g z + d*j + c*k)
    (tay : ‖P (update X A ξ η z) - (P (X z) + D z (A z (ξ z,η z)))‖ ≤ J) :
    ‖residual (fun x => P x+(c,d)) (update X A ξ η) Ω z‖ ≤ (U+V)*C + J := by
  let B := A (z+Ω)
  let e₁ := D z (A z (1,0)) - B (1,0)
  let e₂ := D z (A z (0,1)) - B (T z,1)
  let r := P (update X A ξ η z) - (P (X z) + D z (A z (ξ z,η z)))
  have defect : P (X z)+(c,d)-X (z+Ω) = B (f z+c*i,g z+(d*j+c*k)) := by
    have e := h.defect z hz
    unfold residual at e
    change _ = B ((f z,g z)+(c*i,d*j+c*k))
    unfold B
    rw [map_add,← e,column]
    abel
  have eq := corrected_defect (fun x => P x+(c,d)) (X z) (X (z+Ω)) (D z) (A z) B
    (f z+c*i) (g z+(d*j+c*k)) (T z) (ξ z) (η z) (ξ (z+Ω)) (η (z+Ω)) 0 e₁ e₂ r defect
    (by unfold e₁; abel) (by unfold e₂; abel) (by unfold r update; abel)
    (by rw [dx]; ring) (by rw [dy]; ring)
  unfold residual update
  unfold B at eq
  rw [eq,zero_smul,zero_add,add_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_add_le _ _).trans ?_) tay
  rw [norm_smul,norm_smul]
  exact add_le_add (mul_le_mul bx (h.first z hz) (norm_nonneg _) ((norm_nonneg _).trans bx))
    (mul_le_mul by' (h.second z hz) (norm_nonneg _) ((norm_nonneg _).trans by'))



end RotationSeries

end PlasmaLean.Circular.Construction.Flow

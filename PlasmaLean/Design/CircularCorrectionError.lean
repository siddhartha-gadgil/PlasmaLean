/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCorrectionMean
public import PlasmaLean.Design.CircularCorrectionIdentity

/-! # Quadratic error estimate after the triangular correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

def update (X : ℂ → Angles) (A : ℂ → Angles →L[ℂ] Angles)
    (ξ η : ℂ → ℂ) (z : ℂ) := X z + A z (ξ z,η z)

def residual (P : Angles → Angles) (X : ℂ → Angles) (Ω : ℝ) (z : ℂ) :=
  P (X z) - X (z+Ω)

structure FrameStep (P : Angles → Angles) (X : ℂ → Angles)
    (A D : ℂ → Angles →L[ℂ] Angles) (f g T : ℂ → ℂ) (Ω w C : ℝ) : Prop where
  defect : ∀ z : ℂ, |z.im| < w → residual P X Ω z = A (z+Ω) (f z,g z)
  first : ∀ z : ℂ, |z.im| < w → ‖D z (A z (1,0)) - A (z+Ω) (1,0)‖ ≤ C
  second : ∀ z : ℂ, |z.im| < w → ‖D z (A z (0,1)) - A (z+Ω) (T z,1)‖ ≤ C

theorem FrameStep.remainder {P : Angles → Angles} {X : ℂ → Angles}
    {A D : ℂ → Angles →L[ℂ] Angles} {f g T ξ η : ℂ → ℂ} {Ω w C U V J : ℝ}
    (h : FrameStep P X A D f g T Ω w C) {z : ℂ} (hz : |z.im| < w)
    (bx : ‖ξ z‖ ≤ U) (by' : ‖η z‖ ≤ V)
    (dx : ξ (z+Ω) - ξ z = f z + T z*η z) (dy : η (z+Ω) - η z = g z - avg g)
    (tay : ‖P (update X A ξ η z) - (P (X z) + D z (A z (ξ z,η z)))‖ ≤ J) :
    ‖residual P (update X A ξ η) Ω z - avg g • A (z+Ω) (0,1)‖ ≤ (U+V)*C + J := by
  let B := A (z+Ω)
  let e₁ := D z (A z (1,0)) - B (1,0)
  let e₂ := D z (A z (0,1)) - B (T z,1)
  let r := P (update X A ξ η z) - (P (X z) + D z (A z (ξ z,η z)))
  have eq := corrected_defect P (X z) (X (z+Ω)) (D z) (A z) B (f z) (g z) (T z)
    (ξ z) (η z) (ξ (z+Ω)) (η (z+Ω)) (avg g) e₁ e₂ r (h.defect z hz)
    (by unfold e₁; abel) (by unfold e₂; abel) (by unfold r update; abel) dx dy
  unfold residual update
  unfold B at eq
  rw [eq,add_sub_cancel_left,add_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_add_le _ _).trans ?_) tay
  rw [norm_smul,norm_smul]
  exact add_le_add (mul_le_mul bx (h.first z hz) (norm_nonneg _) ((norm_nonneg _).trans bx))
    (mul_le_mul by' (h.second z hz) (norm_nonneg _) ((norm_nonneg _).trans by'))

end RotationSeries

end PlasmaLean.Circular.Construction.Flow

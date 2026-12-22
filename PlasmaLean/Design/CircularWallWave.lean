/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallOrthogonal

/-! # Real derivatives of Fourier characters on an angular face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric Filter Topology

private def wallEmbed : Plane →L[ℝ] Angles :=
  (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

private theorem faceWave_hasDeriv (k : ℤ × ℤ) (z : Plane) :
    HasFDerivAt (faceWave k)
      (faceWave k z • (((phaseK k).restrictScalars ℝ).comp wallEmbed)) z :=
  (((phaseK k).restrictScalars ℝ).hasFDerivAt.comp z wallEmbed.hasFDerivAt).cexp

theorem faceWave_diff (k : ℤ × ℤ) : Differentiable ℝ (faceWave k) :=
  fun z => (faceWave_hasDeriv k z).differentiableAt

theorem faceWave_deriv (k : ℤ × ℤ) (z u : Plane) :
    fderiv ℝ (faceWave k) z u =
      Complex.I * ((k.1:ℂ)*u.1 + (k.2:ℂ)*u.2) * faceWave k z := by
  rw [(faceWave_hasDeriv k z).fderiv,mul_comm _ (faceWave k z)]
  rfl

theorem faceWave_norm (k : ℤ × ℤ) (z : Plane) : ‖faceWave k z‖ = 1 := by
  rw [faceWave,CoilControl.Newton.wave,Complex.norm_exp,phaseK_apply,Complex.I_mul_re]
  simp [embedPoint]

end Persist

end PlasmaLean.Circular.Construction.Flow

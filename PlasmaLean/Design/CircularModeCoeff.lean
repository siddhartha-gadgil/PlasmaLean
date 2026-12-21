/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs


/-! # Fourier coefficients for a full turn -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

def coeff1 (f : ℝ → ℂ) (j : ℤ) := (2*(Real.pi:ℂ))⁻¹ *
  ∫ t : ℝ in 0..2*Real.pi, f t * Complex.exp (-Complex.I*j*t)

end PlasmaLean.Circular.CoilControl.Newton

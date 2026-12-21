/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularModeDouble
public import PlasmaLean.Design.CircularModeSolve

/-! # Reality of the inverse on real angles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Complex MeasureTheory
open scoped ComplexConjugate

private theorem coeff_conj {f g : ℝ → ℂ} (h : ∀ x, conj (f x) = g x) (j : ℤ) :
    conj (coeff1 f j) = coeff1 g (-j) := by
  have hp : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  unfold coeff1
  rw [map_mul, intervalIntegral.integral_of_le hp, intervalIntegral.integral_of_le hp,
    ← integral_conj]
  simp [← exp_conj, h, map_ofNat]

private theorem phase_conj (k : Mode) (x y : ℝ) :
    conj (phaseK k (x,y)) = phaseK (-k) (x,y) := by
  simp [phaseK_apply]
  ring

/-- Pair opposite modes by conjugation. This also handles the zero mode,
where the quotient defining the inverse is zero. -/
theorem inverse_real {f : Angles → ℂ} (real : ∀ x y : ℝ, (f (x,y)).im = 0)
    (ω x y : ℝ) : (series (invert ω (coeff2 f)) (x,y)).im = 0 := by
  have rows (j : ℤ) (t : ℝ) : conj (row f j t) = row f (-j) t :=
    coeff_conj (f := fun a => f (a,t)) (g := fun a => f (a,t))
      (fun a => conj_eq_iff_im.mpr (real a t)) j
  have coeff (k : Mode) : conj (coeff2 f k) = coeff2 f (-k) :=
    coeff_conj (f := fun t => row f k.1 t) (g := fun t => row f (-k.1) t) (rows k.1) k.2
  apply conj_eq_iff_im.mp
  unfold series
  rw [conj_tsum]
  refine Eq.trans ?_ ((Equiv.neg Mode).tsum_eq (fun k => invert ω (coeff2 f) k * wave k (x,y)))
  apply tsum_congr
  intro k
  have ph : conj (phaseK k (ω,1)) = phaseK (-k) (ω,1) := by simpa using phase_conj k ω 1
  change conj (invert ω (coeff2 f) k * wave k (x,y)) = invert ω (coeff2 f) (-k) * wave (-k) (x,y)
  rw [map_mul, invert, map_div₀, coeff, ph, wave, ← exp_conj, phase_conj]
  rfl

end PlasmaLean.Circular.CoilControl.Newton

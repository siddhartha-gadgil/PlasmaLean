/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Tactic

/-!
# A transverse action for the toroidal pressure-jump Hamiltonian

Use physical-flow linearizing angles with the first angle meridional. The
constant covector perpendicular to the frequency changes the meridional period
without changing the first derivative of the pressure. Its determinant with
the inner magnetic covector is the strictly positive squared guide strength.
-/
public section
namespace PlasmaLean.Equilibrium.SheetCurrentTilt

/-- Oriented coefficient of the wedge of two covectors in angle coordinates. -/
def wedge (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

/-- Pairing of an angle covector with the physical-flow frequency vector. -/
def pairing (a ω : ℝ × ℝ) : ℝ := a.1 * ω.1 + a.2 * ω.2

/-- Shift an action covector in the direction annihilating the frequency. -/
def tilt (a ω : ℝ × ℝ) (s : ℝ) : ℝ × ℝ := (a.1 - s * ω.2, a.2 + s * ω.1)

theorem tilt_pairing (a ω : ℝ × ℝ) (s : ℝ) :
    pairing (tilt a ω s) ω = pairing a ω := by
  simp only [pairing, tilt]
  ring

theorem tilt_wedge (α a ω : ℝ × ℝ) (s : ℝ) :
    wedge α (tilt a ω s) = wedge α a + s * pairing α ω := by
  simp only [wedge, tilt, pairing]
  ring

/-- One constant tilt works at every angle using a lower strength bound
and an upper bound for the untilted action determinant. -/
theorem tilt_uniform_margin (α a ω : ℝ × ℝ) {m L δ : ℝ} (hm : 0 < m)
    (hδ : 0 ≤ δ) (hstrength : m ≤ pairing α ω) (hwed : |wedge α a| ≤ L) :
    δ ≤ wedge α (tilt a ω ((L + δ) / m)) := by
  have hL := (abs_nonneg _).trans hwed
  have hd := (abs_le.mp hwed).1
  rw [tilt_wedge]
  have hs : (L + δ) / m * m ≤ (L + δ) / m * pairing α ω :=
    mul_le_mul_of_nonneg_left hstrength (div_nonneg (add_nonneg hL hδ) hm.le)
  rw [div_mul_cancel₀ _ hm.ne'] at hs
  linarith

/-- A uniform first-order determinant margin survives a controlled action
remainder on the actual trace. This pairs with the positive pressure slope. -/
theorem actual_trace_transverse (α d r : ℝ × ℝ) {t δ : ℝ} (ht : 0 < t)
    (hd : δ ≤ wedge α d) (hr : |wedge α r| < t * δ) :
    0 < wedge α (α + t • d + r) := by
  have heq : wedge α (α + t • d + r) = t * wedge α d + wedge α r := by
    simp only [wedge, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [heq]
  linarith [abs_lt.mp hr, mul_le_mul_of_nonneg_left hd ht.le]

/-- On an admitted action ray, the enclosed toroidal current is exactly
linear in action. A positive lower pressure slope converts it to a current
budget proportional to the dimensional pressure jump. -/
theorem current_budget_of_pressure_slope {I slope meridian p t : ℝ}
    (ht : 0 ≤ t) (hs : 0 < slope) (hP : t * slope ≤ p)
    (hI : I = t * meridian) : |I| ≤ |meridian| / slope * p := by
  rw [hI, abs_mul, abs_of_nonneg ht]
  have h := mul_le_mul_of_nonneg_left hP (show 0 ≤ |meridian| / slope by positivity)
  calc
    _ = |meridian| / slope * (t * slope) := by field_simp
    _ ≤ _ := h

end PlasmaLean.Equilibrium.SheetCurrentTilt

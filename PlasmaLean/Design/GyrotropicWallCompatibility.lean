/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.HarmonicPulseWallExclusion
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Tactic

/-!
# Gyrotropic traces at a curved specular wall

N-351 isolates the mixed azimuthal and normal momentum coefficient in the
first time compatibility condition. The remaining lemmas certify pitch
rigidity, the first-order geometric test and the material readout.
-/

public section
noncomputable section
namespace PlasmaLean.Design.GyrotropicWallCompatibility
open Set

/-- At fixed energy and parallel momentum all streaming terms are quadratic
or lower in the two remaining momentum coordinates. -/
def streaming (a b c d e slope normal tangential u w : ℝ) : ℝ :=
  a + b * u + c * w + d * u ^ 2 + e * w ^ 2 + slope * (normal + tangential) * u * w

/-- The four reflected kinetic traces remove all pure and linear terms,
including unknown normal derivatives and electric-force terms. -/
theorem mixed_streaming (a b c d e slope normal tangential u w : ℝ) :
    streaming a b c d e slope normal tangential u w -
    streaming a b c d e slope normal tangential u (-w) -
    streaming a b c d e slope normal tangential (-u) w +
    streaming a b c d e slope normal tangential (-u) (-w) =
      4 * u * w * slope * (normal + tangential) := by
  unfold streaming
  ring

/-- At fixed energy and pitch a curl-free tangent guide makes the mixed
streaming coefficient twice the mixed second fundamental form. -/
theorem wall_slope_eq_zero {a b c d e slope normal tangential κ u w : ℝ}
    (hu : u ≠ 0) (hw : w ≠ 0) (nonprincipal : κ ≠ 0)
    (vacuum : normal = tangential) (wall : tangential = κ)
    (positive : streaming a b c d e slope normal tangential u w =
      streaming a b c d e slope normal tangential u (-w))
    (negative : streaming a b c d e slope normal tangential (-u) w =
      streaming a b c d e slope normal tangential (-u) (-w)) : slope = 0 := by
  have mixed := mixed_streaming a b c d e slope normal tangential u w
  rw [positive, negative, vacuum, wall] at mixed
  have prod : u * w * κ * slope = 0 := by linarith
  exact (mul_eq_zero.mp prod).resolve_left (mul_ne_zero (mul_ne_zero hu hw) nonprincipal)

/-- Every interior pitch admits four nongrazing directions on its shell. -/
theorem nongrazing_quartet {r s : ℝ} (h : |s| < r) :
    ∃ u : ℝ, 0 < u ∧ s ^ 2 + u ^ 2 + u ^ 2 = r ^ 2 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp h
  have positive : 0 < (r ^ 2 - s ^ 2) / 2 := by
    nlinarith [mul_pos (sub_pos.mpr h₂) (by linarith : 0 < r + s)]
  exact ⟨Real.sqrt _, Real.sqrt_pos.2 positive, by nlinarith [Real.sq_sqrt positive.le]⟩

/-- No parity condition in parallel momentum is needed. -/
theorem constant_on_pitch_shell {r : ℝ} (hr : 0 < r) {F : ℝ → ℝ}
    (slope : ∀ s ∈ Ioo (-r) r, HasDerivAt F 0 s) :
    EqOn F (fun _ => F 0) (Ioo (-r) r) := by
  apply isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun s hs => (slope s hs).differentiableAt.differentiableWithinAt)
    (fun s _ => (hasDerivAt_const s (F 0)).differentiableAt.differentiableWithinAt)
    (fun s hs => (slope s hs).deriv.trans (hasDerivAt_const s (F 0)).deriv.symm)
    (x := 0) (by exact ⟨by linarith, hr⟩) rfl

/-- A continuous equality of any two same-energy angular readings on a
dense set of wall points holds even at umbilics. -/
theorem isotropy_on_wall_closure {W : Type*} [TopologicalSpace W] {A : Set W}
    {F G : W → ℝ} (dense : Dense A) (hF : Continuous F) (hG : Continuous G)
    (iso : EqOn F G A) : F = G :=
  funext fun x => iso.closure hF hG (dense x)

/-- Bilinearity of the second fundamental form in the coordinate frame
gives first-order coefficient h - q. The bracket is the exact remainder
for the displayed first-order tangent-frame parametrization. -/
theorem mixed_curvature_expansion (ε a c q h A B C : ℝ) :
    (1 + ε * a) * (ε * (h + ε * B) + ε * q * (-1 + ε * A)) +
      ε * c * (ε * C + ε * q * (ε * (h + ε * B))) =
    ε * (h - q) + ε ^ 2 * (a * (h - q) + B + q * A + ε * a * (B + q * A) +
      c * C + ε * c * q * (h + ε * B)) := by ring

/-- Fourier differentiation of a Neumann wall primitive yields the gap
between the radial derivative and the value of the potential mode. -/
theorem helical_coefficient (j n value radialDerivative : ℝ) (hn : n ≠ 0) :
    j * n * (radialDerivative / n) - j * value = j * (radialDerivative - value) := by
  field_simp

/-- Positive Bessel radial series, including azimuthal order one, have a
strictly positive derivative-minus-value gap at unit radius. -/
theorem radial_series_gap {j : ℕ} (hj : 1 ≤ j) {a : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (h₁ : 0 < a 1)
    (sum : Summable (fun k : ℕ => ((j : ℝ) + 2 * k - 1) * a k)) :
    0 < ∑' k : ℕ, ((j : ℝ) + 2 * k - 1) * a k := by
  have jpos : (1 : ℝ) ≤ j := by exact_mod_cast hj
  apply sum.tsum_pos (fun k => mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) (ha k)) 1
  apply mul_pos _ h₁
  push_cast
  linarith

/-- A nonzero first-order Fourier coefficient survives a quadratic error
at every sufficiently small positive amplitude. -/
theorem first_order_survives {ε c d err : ℝ} (hε : 0 < ε) (hc : d < |c|)
    (bound : |err| ≤ ε * d) : ε * c + err ≠ 0 := by
  intro zero
  have eq : err = -(ε * c) := by linarith
  rw [eq, abs_neg, abs_mul, abs_of_pos hε] at bound
  exact (not_le_of_gt (mul_lt_mul_of_pos_left hc hε)) bound

/-- Apply the established wall-moment inequality after symmetry has
identified the scalar gas trace with the normal gas trace. -/
theorem isotropic_operating_readout
    (wall : HarmonicPulseWallExclusion.WallMoments) (iso : wall.scalar = wall.normal)
    (floor : 429000 ≤ wall.scalar) : 104000000 < wall.gross := by
  have normalFloor : 429000 ≤ wall.normal := iso ▸ floor
  have bound := (HarmonicPulseWallExclusion.relative_incidence wall normalFloor).2 iso.le
  linarith

end PlasmaLean.Design.GyrotropicWallCompatibility

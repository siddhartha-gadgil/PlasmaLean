/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.AffineMomentum
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Tactic

/-!
# Isolating momentum populations in a relativistic kinetic layer

On a momentum line fixing one cutoff coordinate, the unsuppressed Vlasov
residual is a quadratic plus an affine function times the massive energy.
The other thermal cutoffs have exponentially small tails. Rationalizing
and testing polynomial coefficients separates the unsuppressed population,
including for a moving frame and a time-dependent electric field.
-/

public section
noncomputable section
namespace PlasmaLean.Design.KineticMomentumSymmetry

open Filter Polynomial
open scoped Topology RealInnerProductSpace

/-- A polynomial approaching zero on a real ray vanishes everywhere. -/
theorem polynomial_tail {p : ℝ[X]} (h : Tendsto p.eval atTop (𝓝 0)) : p = 0 := by
  by_cases degree : 0 < p.degree
  · have unbounded := p.tendsto_norm_atTop degree
      (z := id) (by simpa [Real.norm_eq_abs] using tendsto_abs_atTop_atTop)
    exact False.elim (not_tendsto_atTop_of_tendsto_nhds h.norm unbounded)
  · have constant := eq_C_of_degree_le_zero (le_of_not_gt degree)
    rw [constant] at h ⊢
    have := tendsto_nhds_unique h (show Tendsto (C (p.coeff 0)).eval atTop
      (𝓝 (p.coeff 0)) by simp)
    simp [this.symm]

private theorem aligned_coefficients {a b d e k : ℝ} (hk : 0 < k)
    (h₀ : a ^ 2 = k * d ^ 2) (h₁ : a * b = k * d * e)
    (h₂ : b ^ 2 + 2 * a * e = d ^ 2 + k * e ^ 2) (h₃ : b * e = d * e) :
    d = 0 ∧ e = 0 := by
  by_cases he : e = 0
  · subst e
    have hz : a * b = 0 := by simpa using h₁
    rcases mul_eq_zero.mp hz with ha | hb
    · have hd : k * d ^ 2 = 0 := by simpa [ha] using h₀.symm
      exact ⟨by simpa using (mul_eq_zero.mp hd).resolve_left hk.ne', rfl⟩
    · exact ⟨by nlinarith [sq_nonneg d], rfl⟩
  · have hbd := mul_right_cancel₀ he h₃
    subst b
    have hfactor : (2 * a - k * e) * e = 0 := by linear_combination h₂
    have ha := (mul_eq_zero.mp hfactor).resolve_right he
    have hde : (k * e) * d = 0 := by linear_combination d * ha - 2 * h₁
    have hd := (mul_eq_zero.mp hde).resolve_left (mul_ne_zero hk.ne' he)
    rw [hd] at h₀
    have haz : a = 0 := by simpa using h₀
    exact False.elim ((mul_ne_zero hk.ne' he) (by linarith only [haz, ha]))

/-- The strictly massive line energy is not rational in momentum. Neither a
quadratic nor an affine multiple of its square root can conceal the other. -/
theorem mass_shell_coefficients {a b c d e k : ℝ} (hk : 0 < k)
    (h : ∀ t : ℝ, (a + b * t + c * t ^ 2) ^ 2 = (k + t ^ 2) * (d + e * t) ^ 2) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have h₀ : a ^ 2 = k * d ^ 2 := by simpa using h 0
  have h₁ : a * b = k * d * e := by
    linear_combination ((8 * (h 1) - 8 * (h (-1))) - (h 2) + (h (-2))) / 24
  have h₂ : b ^ 2 + 2 * a * c = d ^ 2 + k * e ^ 2 := by
    linear_combination (16 * (h 1) + 16 * (h (-1)) - (h 2) - (h (-2)) - 30 * (h 0)) / 24
  have h₃ : b * c = d * e := by
    linear_combination ((h 2) - (h (-2)) - 2 * (h 1) + 2 * (h (-1))) / 24
  have h₄ : c ^ 2 = e ^ 2 := by
    linear_combination ((h 2) + (h (-2)) - 4 * (h 1) - 4 * (h (-1)) + 6 * (h 0)) / 24
  have hd := sq_eq_sq_iff_eq_or_eq_neg.mp h₄
  have hde : d = 0 ∧ e = 0 := by
    rcases hd with hce | hce
    · subst c
      exact aligned_coefficients hk h₀ h₁ h₂ h₃
    · apply aligned_coefficients (a := -a) (b := -b) hk <;> rw [hce] at h₂ h₃ <;>
        nlinarith only [h₀, h₁, h₂, h₃]
  obtain ⟨rfl, rfl⟩ := hde
  have haz : a = 0 := by simpa using h₀
  have hcz : c = 0 := by simpa using h₄
  exact ⟨haz, by simpa [haz, hcz] using h₂, hcz, rfl, rfl⟩

/-- A second cutoff tending to its empty tail, and a colder species weight,
contribute the remainder here. It suffices that the remainder times the
opposite branch of the algebraic expression tends to zero. -/
theorem separate_line {a b c d e k : ℝ} (hk : 0 < k) (remainder : ℝ → ℝ)
    (stationary : ∀ t, a + b * t + c * t ^ 2 + (d + e * t) * Real.sqrt (k + t ^ 2) = -remainder t)
    (tail : Tendsto (fun t => remainder t *
      (a + b * t + c * t ^ 2 - (d + e * t) * Real.sqrt (k + t ^ 2))) atTop (𝓝 0)) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  let P : ℝ[X] := C a + C b * X + C c * X ^ 2
  let L : ℝ[X] := C d + C e * X
  let R : ℝ[X] := P ^ 2 - (C k + X ^ 2) * L ^ 2
  have heval (t : ℝ) :
      R.eval t = (a + b * t + c * t ^ 2) ^ 2 - (k + t ^ 2) * (d + e * t) ^ 2 := by
    simp [R, P, L]
  have hR : R = 0 := by
    apply polynomial_tail
    convert tail.neg using 1
    · funext t
      rw [heval]
      have hs := Real.sq_sqrt (show 0 ≤ k + t ^ 2 by positivity)
      calc
        _ = (a + b * t + c * t ^ 2 + (d + e * t) * Real.sqrt (k + t ^ 2)) *
          (a + b * t + c * t ^ 2 - (d + e * t) * Real.sqrt (k + t ^ 2)) := by
            linear_combination (d + e * t) ^ 2 * hs
        _ = _ := by rw [stationary]; ring
    · simp
  apply mass_shell_coefficients hk
  intro t
  have hz := heval t
  rw [hR, eval_zero] at hz
  linarith

/-- Once the cutoff has been separated, the even and odd momentum jets
give the spatial Killing and magnetic equations. The remaining energy
coefficient supplies time-independence of the vector and the scalar
electric gauge equation. The scalar and vector offsets are in SI units. -/
theorem relativistic_affine_jet {q offsetRate : ℝ} (charge : q ≠ 0)
    (D : PlasmaLean.Fields.Space →L[ℝ] PlasmaLean.Fields.Space)
    (X G E B velocity : PlasmaLean.Fields.Space)
    (polynomial : ∀ p : PlasmaLean.Fields.Space, inner ℝ (D p) p +
      q * (inner ℝ X (PlasmaLean.Fields.cross p B) + inner ℝ G p) = 0)
    (affine : ∀ p : PlasmaLean.Fields.Space,
      offsetRate + inner ℝ X E + inner ℝ velocity p / q = 0) :
    (∀ p, inner ℝ (D p) p = 0) ∧ (∀ p, inner ℝ X (PlasmaLean.Fields.cross p B) =
      -inner ℝ G p) ∧ velocity = 0 ∧ offsetRate = -inner ℝ X E := by
  have hx := (PlasmaLean.Kinetic.affineMomentum_jet_iff one_ne_zero charge D X G 0 B).mp
    (by simpa using polynomial)
  have scalar := affine 0
  simp only [inner_zero_right, zero_div, add_zero] at scalar
  have vector := affine velocity
  rw [scalar, zero_add, div_eq_zero_iff] at vector
  have vanish := vector.resolve_right charge
  exact ⟨hx.1, hx.2.1, inner_self_eq_zero.mp vanish, by linarith⟩

/-- Orthogonal recentering of an arbitrary affine line in momentum space
produces the positive quadratic used in the mass-shell argument. -/
theorem orthogonal_mass_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p w : E) (orth : inner ℝ p w = 0) (unit : ‖w‖ = 1) (m t : ℝ) :
    m ^ 2 + ‖p + t • w‖ ^ 2 = (m ^ 2 + ‖p‖ ^ 2) + t ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, orth, norm_smul, unit,
    mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- On an orthonormal tangent frame the normal derivative of the frame
is skew in the two tangential indices. Its contribution cancels from
the normal curvature in direction (x,y). -/
theorem surface_curvature_identity {x y d₁ d₂ k₁₁ k₁₂ k₂₂ twist : ℝ}
    (first : 2 * d₁ = k₁₁ * x + (k₁₂ + twist) * y)
    (second : 2 * d₂ = (k₁₂ - twist) * x + k₂₂ * y) :
    k₁₁ * x ^ 2 + 2 * k₁₂ * x * y + k₂₂ * y ^ 2 = 2 * (x * d₁ + y * d₂) := by
  linear_combination -x * first - y * second

/-- A poloidal curvature of at least 0.35/λ per metre forces a signed
strain component greater in magnitude than 0.12/λ for at least one
frame direction. The strain components and curvature are scaled by λ. -/
theorem nominal_surface_strain {x y d₁ d₂ curvature : ℝ}
    (unit : x ^ 2 + y ^ 2 = 1) (observed : 0.35 ≤ |curvature|)
    (geometry : curvature = 2 * (x * d₁ + y * d₂)) :
    0.12 < |d₁| ∨ 0.12 < |d₂| := by
  by_contra! small
  have one := (sq_le_sq₀ (abs_nonneg d₁) (by norm_num : (0 : ℝ) ≤ 0.12)).mpr small.1
  have two := (sq_le_sq₀ (abs_nonneg d₂) (by norm_num : (0 : ℝ) ≤ 0.12)).mpr small.2
  have lower := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 0.35) (abs_nonneg curvature)).mpr observed
  rw [sq_abs] at one two lower
  have cs : (x * d₁ + y * d₂) ^ 2 ≤ d₁ ^ 2 + d₂ ^ 2 := by
    calc
      _ ≤ (x ^ 2 + y ^ 2) * (d₁ ^ 2 + d₂ ^ 2) := by nlinarith only [sq_nonneg (x * d₂ - y * d₁)]
      _ = _ := by rw [unit, one_mul]
  rw [geometry] at lower
  nlinarith only [cs, lower, one, two]

/-- Polarizing the two necessary affine momentum equations contradicts
a nonzero normal curvature expressed through their frame derivatives. -/
theorem no_tangent_killing_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D₁ D₂ : E →L[ℝ] E) (h n : E) (x y k : ℝ) (curved : k ≠ 0)
    (geometry : k = x * (inner ℝ (D₁ h) n + inner ℝ (D₁ n) h) +
      y * (inner ℝ (D₂ h) n + inner ℝ (D₂ n) h)) :
    ¬ ((∀ p, inner ℝ (D₁ p) p = 0) ∧ (∀ p, inner ℝ (D₂ p) p = 0)) := by
  rintro ⟨first, second⟩
  have polar (D : E →L[ℝ] E) (jet : ∀ p, inner ℝ (D p) p = 0) :
      inner ℝ (D h) n + inner ℝ (D n) h = 0 := by
    have both := jet (h + n)
    simp only [map_add, inner_add_left, inner_add_right] at both
    linarith only [both, jet h, jet n]
  exact curved (by simpa [polar D₁ first, polar D₂ second] using geometry)

/-- A rigid Euclidean motion of constant length on a neighborhood has
no rotational derivative. Squared lengths at three equally spaced
points already detect its linear part along that line. -/
theorem unit_rigid_direction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v w : E} (forward : ‖v + w‖ ^ 2 = ‖v‖ ^ 2) (backward : ‖v - w‖ ^ 2 = ‖v‖ ^ 2) :
    w = 0 := by
  rw [norm_add_sq_real] at forward
  rw [norm_sub_sq_real] at backward
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])

end PlasmaLean.Design.KineticMomentumSymmetry

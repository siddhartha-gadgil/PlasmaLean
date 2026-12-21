/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.LabelDrift
public import PlasmaLean.Theory.Kinetic.GyroNoether

/-!
# Exact parallel dynamics of Littlejohn guiding centres in a vacuum field

In a nonvanishing curl-free field the cross-field drift of the Littlejohn model (a supplied
model) is a multiple of `b × ∇|B|`. It is therefore orthogonal to `B` and to `∇|B|`. Three
consequences are exact, with no smallness assumption:

* `potential_hasDerivAt`: if `B = ∇χ` at the guiding centre then `d/dt χ(X) = v_∥ |B|`;
* `strength_hasDerivAt`: `d/dt |B(X)| = v_∥ b·∇|B|`;
* `parallel_hasDerivAt`: `d/dt v_∥ = -(μ/m) b·∇|B|`.

So the potential, the field strength and the parallel velocity change exactly as for a particle
that follows the field line; the drift only changes which field line the guiding centre is on.

* `rate_reduced`: the rate of a field-line label `L` is
  `(q|B|²)⁻¹ ⟪∇H_p, ∇L × B⟫`, where `H_p(y) = p²|B(y)|²/(2m) + μ|B(y)|` is the Hamiltonian at
  fixed `p = m v_∥/|B|`. In coordinates `(α, β, χ)` with `B = ∇α × ∇β = ∇χ` this is the
  canonical form `q α' = -∂H/∂β`, `q β' = ∂H/∂α`, `χ' = ∂H/∂p`, with `p` conjugate to `χ`.

These are the inputs of an averaged estimate for the bounce action: the fast pair `(χ, p)` and
the slow labels form a canonical slow-fast system.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Kinetic.VacuumParallel
open Fields GCLittlejohn Contract Set LabelDrift
open scoped RealInnerProductSpace

variable {B : Space → Space} {m q μ : ℝ}

private theorem cross_smul_left (c : ℝ) (u w : Space) : cross (c • u) w = c • cross u w := by
  simp only [cross, WithLp.ofLp_smul, map_smul, LinearMap.smul_apply, WithLp.toLp_smul]

/-- The drift is orthogonal to the field. -/
theorem inner_field_drift (w : Space × ℝ) : ⟪B w.1, drift B m q μ w⟫ = 0 := by
  simp only [drift, bhat, cross_smul_left, inner_smul_right, inner_cross_self, mul_zero]

/-- The drift is orthogonal to the gradient of the field strength. -/
theorem inner_grad_drift (w : Space × ℝ) : ⟪gradAbsB B w.1, drift B m q μ w⟫ = 0 := by
  simp only [drift, inner_smul_right, inner_cross_self', mul_zero]

/-- The parallel acceleration in a nonvanishing curl-free field. -/
theorem parallel_vacuum {x : Space} (nzero : B x ≠ 0) (diff : DifferentiableAt ℝ B x)
    (nocurl : curl (fderiv ℝ B x) = 0) (v : ℝ) :
    (littlejohnVelocity B m q μ (x, v)).2 = -(μ / m) * ⟪bhat B x, gradAbsB B x⟫ := by
  have hn := norm_ne_zero_iff.mpr nzero
  have orth : ⟪cross (bhat B x) (gradAbsB B x), gradAbsB B x⟫ = 0 := by
    rw [real_inner_comm, inner_cross_self']
  simp only [littlejohnVelocity, Bstar]
  rw [VacuumLittlejohnLocal.parallel_eq_norm nzero diff nocurl, curlb_vacuum nzero diff nocurl]
  simp only [inner_add_left, inner_smul_left, orth, mul_zero, add_zero, RCLike.conj_to_real]
  rw [bhat, inner_smul_left, RCLike.conj_to_real]
  ring

section Orbit

variable {z : ℝ → Space × ℝ} {s : ℝ}

private theorem position_hasDerivAt (ode : HasDerivAt z (littlejohnVelocity B m q μ (z s)) s)
    (nzero : B (z s).1 ≠ 0) (diff : DifferentiableAt ℝ B (z s).1)
    (nocurl : curl (fderiv ℝ B (z s).1) = 0) (hq : q ≠ 0) :
    HasDerivAt (fun t => (z t).1)
      (((z s).2 / ‖B (z s).1‖) • B (z s).1 + drift B m q μ (z s)) s := by
  have pos : HasDerivAt (fun t => (z t).1) (littlejohnVelocity B m q μ (z s)).1 s :=
    (ContinuousLinearMap.fst ℝ Space ℝ).hasFDerivAt.comp_hasDerivAt s ode
  rwa [show z s = ((z s).1, (z s).2) from rfl, velocity_vacuum nzero diff nocurl hq] at pos

/-- **The drift does not move the potential.** If `B` is the gradient of `χ` at the guiding
centre, then `χ` changes at the rate `v_∥ |B|`. -/
theorem potential_hasDerivAt {χ : Space → ℝ}
    (ode : HasDerivAt z (littlejohnVelocity B m q μ (z s)) s)
    (nzero : B (z s).1 ≠ 0) (diff : DifferentiableAt ℝ B (z s).1)
    (nocurl : curl (fderiv ℝ B (z s).1) = 0) (hq : q ≠ 0)
    (grad : HasGradientAt χ (B (z s).1) (z s).1) :
    HasDerivAt (fun t => χ (z t).1) ((z s).2 * ‖B (z s).1‖) s := by
  have hn := norm_ne_zero_iff.mpr nzero
  have h := grad.hasFDerivAt.comp_hasDerivAt s (position_hasDerivAt ode nzero diff nocurl hq)
  have value : (z s).2 * ‖B (z s).1‖ = (InnerProductSpace.toDual ℝ Space (B (z s).1))
      (((z s).2 / ‖B (z s).1‖) • B (z s).1 + drift B m q μ (z s)) := by
    simp only [InnerProductSpace.toDual_apply_apply, inner_add_right, inner_smul_right,
      inner_field_drift, add_zero, real_inner_self_eq_norm_sq]
    field_simp
  rw [value]
  exact h

/-- **The drift does not change the field strength.** -/
theorem strength_hasDerivAt (ode : HasDerivAt z (littlejohnVelocity B m q μ (z s)) s)
    (nzero : B (z s).1 ≠ 0) (diff : DifferentiableAt ℝ B (z s).1)
    (nocurl : curl (fderiv ℝ B (z s).1) = 0) (hq : q ≠ 0) :
    HasDerivAt (fun t => ‖B (z t).1‖)
      ((z s).2 * ⟪bhat B (z s).1, gradAbsB B (z s).1⟫) s := by
  have dn : HasGradientAt (fun y => ‖B y‖) (gradAbsB B (z s).1) (z s).1 :=
    (diff.norm ℝ nzero).hasGradientAt
  have h := dn.hasFDerivAt.comp_hasDerivAt s (position_hasDerivAt ode nzero diff nocurl hq)
  have value : (z s).2 * ⟪bhat B (z s).1, gradAbsB B (z s).1⟫ =
      (InnerProductSpace.toDual ℝ Space (gradAbsB B (z s).1))
        (((z s).2 / ‖B (z s).1‖) • B (z s).1 + drift B m q μ (z s)) := by
    simp only [InnerProductSpace.toDual_apply_apply, inner_add_right, inner_smul_right,
      inner_grad_drift, add_zero, bhat, inner_smul_left, RCLike.conj_to_real,
      real_inner_comm (B (z s).1)]
    ring
  rw [value]
  exact h

/-- The parallel velocity changes through the mirror force alone. -/
theorem parallel_hasDerivAt (ode : HasDerivAt z (littlejohnVelocity B m q μ (z s)) s)
    (nzero : B (z s).1 ≠ 0) (diff : DifferentiableAt ℝ B (z s).1)
    (nocurl : curl (fderiv ℝ B (z s).1) = 0) :
    HasDerivAt (fun t => (z t).2)
      (-(μ / m) * ⟪bhat B (z s).1, gradAbsB B (z s).1⟫) s := by
  have par : HasDerivAt (fun t => (z t).2) (littlejohnVelocity B m q μ (z s)).2 s :=
    (ContinuousLinearMap.snd ℝ Space ℝ).hasFDerivAt.comp_hasDerivAt s ode
  rwa [show z s = ((z s).1, (z s).2) from rfl, parallel_vacuum nzero diff nocurl] at par

end Orbit

/-- The Hamiltonian at fixed momentum `p = m v_∥/|B|` conjugate to the potential. -/
def reduced (m μ : ℝ) (B : Space → Space) (p : ℝ) (y : Space) : ℝ :=
  p ^ 2 * ‖B y‖ ^ 2 / (2 * m) + μ * ‖B y‖

theorem reduced_eq_hamiltonian {x : Space} (nzero : B x ≠ 0) (v : ℝ) :
    reduced m μ B (m * v / ‖B x‖) x = hamiltonian m μ B x v := by
  have hn := norm_ne_zero_iff.mpr nzero
  simp only [reduced, hamiltonian]
  field_simp

theorem reduced_hasGradientAt {x : Space} (nzero : B x ≠ 0) (diff : DifferentiableAt ℝ B x)
    (p : ℝ) :
    HasGradientAt (reduced m μ B p) ((p ^ 2 * ‖B x‖ / m + μ) • gradAbsB B x) x := by
  have dn : HasGradientAt (fun y => ‖B y‖) (gradAbsB B x) x := (diff.norm ℝ nzero).hasGradientAt
  have scalar : HasDerivAt (fun n : ℝ => p ^ 2 * n ^ 2 / (2 * m) + μ * n)
      (p ^ 2 * ‖B x‖ / m + μ) ‖B x‖ := by
    have h := (((hasDerivAt_pow 2 ‖B x‖).const_mul (p ^ 2)).div_const (2 * m)).add
      ((hasDerivAt_id ‖B x‖).const_mul μ)
    have value : p ^ 2 * ‖B x‖ / m + μ =
        p ^ 2 * (((2 : ℕ) : ℝ) * ‖B x‖ ^ (2 - 1)) / (2 * m) + μ * 1 := by
      norm_num
      ring
    rw [value]
    exact h
  have h := scalar.comp_hasFDerivAt x dn.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact h

/-- **Hamiltonian form of the label rate.** In a nonvanishing curl-free field the rate of a
label is the derivative of the fixed-momentum Hamiltonian along `∇L × B`, divided by `q|B|²`. -/
theorem rate_reduced {L : Space → ℝ} {x : Space} (nzero : B x ≠ 0)
    (diff : DifferentiableAt ℝ B x) (nocurl : curl (fderiv ℝ B x) = 0) (v : ℝ) :
    rate B L m q μ (x, v) = (q * ‖B x‖ ^ 2)⁻¹ *
      ⟪gradient (reduced m μ B (m * v / ‖B x‖)) x, cross (gradient L x) (B x)⟫ := by
  have hn := norm_ne_zero_iff.mpr nzero
  rw [rate_vacuum nzero diff nocurl, (reduced_hasGradientAt nzero diff _).gradient,
    inner_smul_left, inner_cross_cyclic (gradAbsB B x), bhat, cross_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  field_simp

/-- Sanity: in a uniform field `F ≠ 0` with potential `⟪F, ·⟫`, the potential rate `v |F|` is
that of straight motion along `F` with speed `v`. -/
theorem potential_const (F : Space) (hF : F ≠ 0) (v : ℝ) :
    ⟪F, (v / ‖F‖) • F + drift (fun _ => F) m q μ (F, v)⟫ = v * ‖F‖ := by
  have hn := norm_ne_zero_iff.mpr hF
  rw [inner_add_right, inner_field_drift (B := fun _ => F) (F, v), add_zero, inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp

end PlasmaLean.Kinetic.VacuumParallel

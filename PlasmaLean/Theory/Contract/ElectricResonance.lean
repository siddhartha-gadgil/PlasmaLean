/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Contract.ElectricBandContract
public import PlasmaLean.Theory.Fields.QSLinearSystem

/-!
# A resonance example for the electric drift (Q-38, N-220)

Source: "Proofs for PlasmaLean" (15 December 2026), Q-38, p. 4, assessed in N-220.

Uniform axial field `B₀ e_z` with `B₀ > 0`, `ψ = (x² + y²)/2` and `Φ = ω B₀ ψ`. The electric
Littlejohn equations reduce to `ẋ = −ω y`, `ẏ = ω x`, `ż = v`, `v̇ = 0` (`velocity_eq`), for any
mass, nonzero charge and moment. The rigid rotation with axial streaming is an orbit
(`rotation_orbit`), and the phase `jθ − 2πkz/ℓ` is constant exactly when `jω = 2πkv/ℓ`
(`phase_const_iff`). A uniform field has no trapped reference births
(`not_regularMirrorBirth_const`), so this example only illustrates the kinematics.
-/

@[expose] public section
noncomputable section

open Set Real
open scoped RealInnerProductSpace

namespace PlasmaLean.Contract.Electric.Resonance

open Kinetic Kinetic.GCLittlejohn Fields Fields.QSLinear

/-- The uniform axial field. -/
def axial (B₀ : ℝ) : Space := vec3 0 0 B₀

/-- The flux potential `ω B₀ (x² + y²)/2`. -/
def potential (ω B₀ : ℝ) (x : Space) : ℝ := ω * B₀ * ((x 0) ^ 2 + (x 1) ^ 2) / 2

theorem norm_axial {B₀ : ℝ} (hB : 0 < B₀) : ‖axial B₀‖ = B₀ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [axial, vec3, Real.sqrt_sq_eq_abs, abs_of_pos hB]

theorem hasGradientAt_potential (ω B₀ : ℝ) (x : Space) :
    HasGradientAt (potential ω B₀) (vec3 (ω * B₀ * x 0) (ω * B₀ * x 1) 0) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := x)
  have h := ((h0.pow 2).add (h1.pow 2)).const_mul (ω * B₀ / 2)
  have e : potential ω B₀ = fun y => ω * B₀ / 2 *
      ((fun x => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) x ^ 2) +
        fun x => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) x ^ 2) y := by
    funext y
    simp only [potential, Pi.add_apply]
    change _ = ω * B₀ / 2 * (y 0 ^ 2 + y 1 ^ 2)
    ring
  rw [e]
  refine h.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, inner_coords, vec3_zero, vec3_one, vec3_two,
    FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  push_cast
  ring_nf
  rfl

theorem gradient_potential (ω B₀ : ℝ) (x : Space) :
    gradient (potential ω B₀) x = vec3 (ω * B₀ * x 0) (ω * B₀ * x 1) 0 :=
  (hasGradientAt_potential ω B₀ x).gradient

/-- **The reduced equations**: `ẋ = −ω y`, `ẏ = ω x`, `ż = v`, `v̇ = 0`. -/
theorem velocity_eq {m q μ ω B₀ : ℝ} (hq : q ≠ 0) (hB : 0 < B₀) (w : Space × ℝ) :
    electricVelocity (fun _ => axial B₀) m q μ (potential ω B₀) w =
      (vec3 (-ω * w.1 1) (ω * w.1 0) w.2, 0) := by
  have hne : axial B₀ ≠ 0 := fun h => by
    have := norm_axial hB
    rw [h, norm_zero] at this
    exact hB.ne this
  have hg : gradAbsB (fun _ : Space => axial B₀) w.1 = 0 := by simp [gradAbsB]
  have hb : bhat (fun _ : Space => axial B₀) w.1 = vec3 0 0 1 := by
    rw [bhat, norm_axial hB]
    ext i; fin_cases i <;> simp [axial, vec3, hB.ne']
  simp only [electricVelocity, BstarPar_const m q _ hne, norm_axial hB, Bstar, curlb_const,
    smul_zero, add_zero, forceG, hg, gradient_potential, hb, zero_add]
  refine Prod.ext ?_ ?_
  · ext i; fin_cases i <;>
      simp [axial, vec3, cross_apply_zero, cross_apply_one, cross_apply_two] <;>
      field_simp
  · simp [inner_coords, axial]

/-- **The rigid rotation with axial streaming is an electric orbit** for every birth radius,
angle and height. -/
theorem rotation_orbit {m q μ ω B₀ : ℝ} (hq : q ≠ 0) (hB : 0 < B₀) (r θ₀ z₀ v : ℝ) (t : ℝ) :
    EBirthOrbitOn (fun _ => axial B₀) m q (potential ω B₀)
      (vec3 (r * cos θ₀) (r * sin θ₀) z₀, v, μ)
      (fun s => (vec3 (r * cos (θ₀ + ω * s)) (r * sin (θ₀ + ω * s)) (z₀ + v * s), v)) t := by
  refine ⟨by simp, fun s _ => ?_⟩
  rw [velocity_eq hq hB]
  have hθ : HasDerivAt (fun s => θ₀ + ω * s) ω s := by
    simpa using ((hasDerivAt_id s).const_mul ω).const_add θ₀
  have hc := ((hθ.cos).const_mul r)
  have hs := ((hθ.sin).const_mul r)
  have hz : HasDerivAt (fun s => z₀ + v * s) v s := by
    simpa using ((hasDerivAt_id s).const_mul v).const_add z₀
  have hvec : HasDerivAt (fun s => vec3 (r * cos (θ₀ + ω * s)) (r * sin (θ₀ + ω * s))
      (z₀ + v * s)) (vec3 (r * (-sin (θ₀ + ω * s) * ω)) (r * (cos (θ₀ + ω * s) * ω)) v) s := by
    have e : (fun s => vec3 (r * cos (θ₀ + ω * s)) (r * sin (θ₀ + ω * s)) (z₀ + v * s)) =
        fun s => (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm
          ![r * cos (θ₀ + ω * s), r * sin (θ₀ + ω * s), z₀ + v * s] := rfl
    rw [e]
    have hpi : HasDerivAt (fun s => ![r * cos (θ₀ + ω * s), r * sin (θ₀ + ω * s), z₀ + v * s])
        ![r * (-sin (θ₀ + ω * s) * ω), r * (cos (θ₀ + ω * s) * ω), v] s := by
      rw [hasDerivAt_pi]
      intro i; fin_cases i
      · exact hc
      · exact hs
      · exact hz
    exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt
      |>.comp_hasDerivAt s hpi
  have hv : HasDerivAt (fun _ : ℝ => v) 0 s := hasDerivAt_const s v
  convert hvec.prodMk hv using 2
  simp only [vec3_zero, vec3_one]
  congr 1 <;> ring

/-- **Resonance condition.** Along the rotation, the phase `j θ − 2π k z/ℓ` is constant exactly
when `j ω = 2π k v/ℓ`. -/
theorem phase_const_iff (j k ℓ ω v θ₀ z₀ : ℝ) :
    (∀ t, j * (θ₀ + ω * t) - 2 * π * k * (z₀ + v * t) / ℓ = j * θ₀ - 2 * π * k * z₀ / ℓ) ↔
      j * ω = 2 * π * k * v / ℓ := by
  constructor
  · intro h
    have := h 1
    have e : j * (θ₀ + ω * 1) - 2 * π * k * (z₀ + v * 1) / ℓ =
        (j * θ₀ - 2 * π * k * z₀ / ℓ) + (j * ω - 2 * π * k * v / ℓ) := by ring
    linarith
  · intro h t
    have e : j * (θ₀ + ω * t) - 2 * π * k * (z₀ + v * t) / ℓ =
        (j * θ₀ - 2 * π * k * z₀ / ℓ) + t * (j * ω - 2 * π * k * v / ℓ) := by ring
    rw [e, h, sub_self, mul_zero, add_zero]

/-- The uniform field supports no trapped reference birth, so the resonance example does not
by itself bear on the band. -/
theorem no_trapped_birth (B₀ : ℝ) (x : Space) (height : ℝ) :
    ¬ RegularMirrorBirth (fun _ => axial B₀) x height :=
  not_regularMirrorBirth_const _ x height

end PlasmaLean.Contract.Electric.Resonance

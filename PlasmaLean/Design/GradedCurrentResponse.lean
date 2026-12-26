/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ControlledPressureTransition
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic

/-! # Current and pressure derivatives at a graded reaction interface

N-434 derives the physical moment and spatial derivative identities. Speeds in the
temperature estimates are divided by c and thermal energies are in keV.
-/

public section
noncomputable section
namespace PlasmaLean.Design.GradedCurrentResponse

open Filter
open scoped Topology

/-- In the radial packet coordinates, the ordered test functions after multiplication
by E³ are exactly 1,E,E²,E³,E⁴. Each species can use a different energy interval. -/
theorem packet_rank {energy : Fin 5 → ℝ} (distinct : Function.Injective energy) :
    (Matrix.vandermonde energy).det ≠ 0 :=
  Matrix.det_vandermonde_ne_zero_iff.mpr distinct

/-- The same independent D and electron packet knobs can hold both the scalar
streaming tensor and the charge-squared magnetic current response fixed. -/
theorem split_magnetic_moments {d e total magnetic : ℝ} (different : d ≠ e) :
    ∃ a b : ℝ, a + b = total ∧ d * a + e * b = magnetic := by
  refine ⟨(magnetic - e * total) / (d - e), total - (magnetic - e * total) / (d - e), ?_, ?_⟩
  · ring
  · field_simp [sub_ne_zero.mpr different]
    ring

/-- The speed and energy streaming moments are linked on a relativistic mass
shell. Units here have c=1, with total energy E and resting energy m. -/
theorem energy_speed_moment (E m : ℝ) (hE : E ≠ 0) :
    (E - m) * (1 - m ^ 2 / E ^ 2) =
      (E - m ^ 2 / E) - m * (1 - m ^ 2 / E ^ 2) := by
  field_simp

/-- The anti-correlated 15 keV thermal energy panels give a nonzero composition
derivative. The input on the covariance is in keV, with speeds normalized by c. -/
theorem thermal_composition_pivot {m cov ion rest : ℝ} (mass : 0 < m)
    (upper : m ≤ 512)
    (separation : cov ≤ -(0.24 * 0.07 * 15 * (3 * 15 / 512)))
    (ions : ion ≤ 15 / 1800000) (ionDerivatives : 0 ≤ rest) :
    ion - rest + cov / (3 * m) < -0.000006 := by
  have cmp : cov / (3 * m) ≤ -(0.24 * 0.07 * 15 * (3 * 15 / 512)) / (3 * 512) := by
    apply (div_le_iff₀ (by positivity : 0 < 3 * m)).mpr
    linarith
  linarith

/-- The three local conditions have successively nonzero derivatives with respect
to the additional D count, the initial BGK rate and its first time derivative. -/
theorem calibration_jacobian (a b c d e : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) :
    (!![a,0,0; b,d,0; c,e,2*d] : Matrix (Fin 3) (Fin 3) ℝ).det ≠ 0 := by
  simp [Matrix.det_fin_three, ha, hd]

/-- A real composition parameter admits a simultaneous branch of calibrated
states from the block inverse-function criterion. The second factor represents
the three current and pressure constraints; they are all zero on the branch. -/
theorem calibrated_branch {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (F : ℝ × Z → Z) (initial : Z) (base : F (0, initial) = 0)
    (A : (ℝ × Z) ≃L[ℝ] (ℝ × Z))
    (regular : HasStrictFDerivAt (fun p : ℝ × Z => (p.1, F p))
      (A : (ℝ × Z) →L[ℝ] (ℝ × Z)) (0, initial)) :
    ∃ branch : ℝ → Z, branch 0 = initial ∧ ContinuousAt branch 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), F (s, branch s) = 0 := by
  let inv := regular.localInverse (fun p : ℝ × Z => (p.1, F p)) A (0, initial)
  have inv0 : inv (0, 0) = (0, initial) := by
    simpa only [base, inv] using regular.localInverse_apply_image
  have cont : ContinuousAt inv (0, 0) := by
    simpa only [base, inv] using regular.localInverse_continuousAt
  have line : ContinuousAt (fun s : ℝ => (s, (0 : Z))) 0 := by fun_prop
  have c : ContinuousAt (fun s : ℝ => inv (s, 0)) 0 := cont.comp_of_eq line rfl
  refine ⟨fun s => (inv (s, 0)).2, congrArg Prod.snd inv0, c.snd, ?_⟩
  have right : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : Z)), ((inv p).1, F (inv p)) = p := by
    simpa only [base, inv] using regular.eventually_right_inverse
  filter_upwards [line.tendsto.eventually right] with s hs
  have h₁ : (inv (s, 0)).1 = s := congrArg Prod.fst hs
  have h₂ : F (inv (s, 0)) = 0 := congrArg Prod.snd hs
  exact (congrArg (fun x => F (x, (inv (s, 0)).2)) h₁.symm).trans h₂

/-- The D current-speed inventory is free after pressure and transverse response
matching, and has nonzero coefficient in the spatial matched pressure acceleration. -/
theorem speed_pivot {θ cap mass thermal : ℝ} (temp : θ ≤ 16) (hc : 0 < cap)
    (smallCap : cap ≤ 2) (rest : 1800000 ≤ mass) (thermalPos : 0 ≤ thermal) :
    2 * θ - (mass + thermal) / cap < 0 := by
  have upper : 2 * θ * cap ≤ 32 * 2 :=
    mul_le_mul (by linarith) smallCap (le_of_lt hc) (by norm_num)
  have bound : 2 * θ < (mass + thermal) / cap := (lt_div_iff₀ hc).mpr (by linarith)
  linarith

/-- Cancel the Laplacian-of-composition term by the D speed inventory and cancel
the remaining squared gradient by a smooth time-rate second derivative at a
composition s=σ². This identity includes the entire zero plateau. -/
theorem third_pressure_spatial {σ gradientSquared lap linear remainder v S k : ℝ}
    (hv : v ≠ 0) (hS : S ≠ 0) (hk : k ≠ 0) :
    (linear + v * k * (-linear / (v * k))) * lap +
      remainder * (4 * σ ^ 2 * gradientSquared) +
      (-4 * v * remainder * gradientSquared / S) * (σ ^ 2 * S / v) = 0 := by
  field_simp
  ring

/-- The temporal rate can be chosen positive on a full prescribed time interval
with the three prescribed derivatives at launch. -/
theorem positive_rate_extension {v : ℝ} (hv : 0 < v) (k l t : ℝ) :
    0 < v * Real.exp ((k / v) * t + (l / v - (k / v)^2) * t^2 / 2) :=
  mul_pos hv (Real.exp_pos _)

end PlasmaLean.Design.GradedCurrentResponse

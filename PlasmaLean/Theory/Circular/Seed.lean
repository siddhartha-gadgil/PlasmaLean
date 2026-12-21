/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.FourierJet

/-! # Harmonic seed for the circular mirror with three rotations -/

@[expose] public section
noncomputable section

namespace PlasmaLean.Circular.Seed
open Harmonic Polynomial Real
open FourierJet (ray harmonic_fourier)

/-- The specified Cauchy jets. The azimuthal potential 2φ is added separately. -/
def Fits (p : Polynomial (Plane ℝ)) : Prop := ∀ t : ℝ,
    (ray t (eval 0 p)).coeff 0 = -sin t ∧
    (ray t (eval 0 p)).coeff 1 = 0 ∧
    (ray t (eval 0 p)).coeff 2 = -sin t/4 - (5/4)*(2-cos t)*sin (6*t) ∧
    (ray t (eval 0 (derivative p))).coeff 0 = 0 ∧
    (ray t (eval 0 (derivative p))).coeff 1 = (5/2)*(2-cos t)*cos (6*t)

private def traceSine (m : ℕ) : Polynomial ℝ :=
  if m = 1 then C (-1) + monomial 2 (-1/4)
  else if m = 6 then monomial 2 (-5/2) else monomial 2 (5/8)

private def normalCosine (m : ℕ) : Polynomial ℝ :=
  if m = 6 then monomial 1 5 else monomial 1 (-5/4)

/-- A single Cartesian harmonic polynomial meets all five circular jet constraints. -/
theorem seed : ∃ p : Polynomial (Plane ℝ), IsHarmonic p ∧ Fits p := by
  obtain ⟨p, hp, h, k⟩ := harmonic_fourier {1,5,6,7} {5,6,7} 3 2
    (fun _ => 0) traceSine normalCosine (fun _ => 0)
  refine ⟨p,hp,?_⟩
  intro t
  rw [h t 0 (by norm_num), h t 1 (by norm_num), h t 2 (by norm_num),
    k t 0 (by norm_num), k t 1 (by norm_num)]
  have z (i : ℕ) : (traceSine 1).coeff i =
      (if i = 0 then -1 else 0) + (if i = 2 then -1/4 else 0) := by
    unfold traceSine
    rw [ite_eq_left rfl, coeff_add, coeff_C, coeff_monomial]
    simp [eq_comm, Finsupp.single_apply]
  simp only [Finset.sum_insert (by norm_num : (1:ℕ) ∉ ({5,6,7} : Finset ℕ)), z]
  norm_num [Finset.sum_insert, traceSine, normalCosine, coeff_monomial, coeff_C]
  rw [show 5*t = 6*t-t by ring, show 7*t = 6*t+t by ring,
    sin_sub, sin_add, cos_sub, cos_add]
  constructor <;> ring

end PlasmaLean.Circular.Seed

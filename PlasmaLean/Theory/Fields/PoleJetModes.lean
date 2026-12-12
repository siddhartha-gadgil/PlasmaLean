/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.PoleJetCore
public import PlasmaLean.Theory.Fields.PoleJetLink

/-!
# Only the translation modes pass the linearized rank test (note §14–15)

Combines link (B) (`pole_zero_of_snd`, default build) with the pole test (`pole_eq_zero`,
on demand): for the axisymmetric leading harmonic `H₀` of degree `L ≥ 1` and a nonzero harmonic
`h` of degree `L + j` and mode `k ≥ 1`, if the `τ`-linear part of the rank numerator of
`S^j V₀ + τ V₁` vanishes, then `j = k = 1`.

On-demand module. Part of Q-40 (N-219).
-/

@[expose] public section

namespace PlasmaLean.Fields.PoleJet

open MvPolynomial
open PlasmaLean.Fields.NullCone (hgradR detV)

/-- **Only the translation modes survive.** -/
theorem modes_eq_one {L j k : ℕ} (hL : 1 ≤ L) (hj : 1 ≤ j) (hk : 1 ≤ k) {H0 h : CP}
    (hH : H0.IsHomogeneous L) (rH : rotOp H0 = 0) (lH : MvPolynomial.laplacian H0 = 0)
    (nH : H0 ≠ 0) (hh : h.IsHomogeneous (L + j)) (rh : rotOp h = C (Complex.I * k) * h)
    (lh : MvPolynomial.laplacian h = 0) (nh : h ≠ 0)
    (h0 : snd (detV (2 * (L + j) + 3)
      (VsymC (fun i => normSq (Fin 3) ℂ ^ j * hgradR (2 * L + 1) H0 i)
        (hgradR (2 * (L + j) + 1) h))) = 0) :
    j = 1 ∧ k = 1 := by
  obtain ⟨p1, p2⟩ := pole_zero_of_snd hH rH lH nH hh rh lh nh h0
  have := pole_eq_zero (by exact_mod_cast hL) (by exact_mod_cast hj) (by exact_mod_cast hk) p1 p2
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

end PlasmaLean.Fields.PoleJet

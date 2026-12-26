/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSpectralRecovery

/-! # Uniform weighted load estimates and scalar inclusions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open CoilControl CoilControl.SmoothBoundary
open scoped ComplexConjugate

open MeasureTheory

namespace Frequency

variable {s : ℕ}

/-- Loss of one derivative changes only the normalization of scalar coefficients. -/
theorem amplitude_loseOne (s : ℕ) (x : ScalarModes) :
    amplitude s (loseOne id x) = amplitude (s+1) x := by
  funext k
  change loseOne id x k / R k 0 ^ s = x k / R k 0 ^ (s+1)
  rw [loseOne_apply,pow_succ,id_eq]
  have p := zero_lt_one.trans_le (one_le k 0)
  field_simp

/-- Synthesis commutes with the inclusion from the next Sobolev order. -/
theorem synthesis_loseOne (s : ℕ) (x : ScalarModes) :
    synthesis s (loseOne id x) = synthesis (s+1) x := by
  funext q
  simp only [synthesis,harmonicTerm,amplitude_loseOne]

/-- On symmetric frequency sets the weighted mass is exactly the truncated squared norm. -/
theorem loadMass_synthesis_eq (hs : 4 ≤ s) {S : Finset FaceMode}
    (sym : ∀ k ∈ S, -k ∈ S) (x : ScalarModes) :
    loadMass S (s+1) (synthesis s x) = ∑ k ∈ S, (x k)^2 := by
  unfold loadMass
  simp_rw [loadCoeff_synthesis hs]
  rw [realCoeff_mass sym _ (fun k => weight (s+1) k ^ 2) (by simp [weight,R])]
  apply Finset.sum_congr rfl
  intro k _
  change weight (s+1) k ^ 2 * (x k / R k 0 ^ s)^2 = _
  have p := zero_lt_one.trans_le (one_le k 0)
  simp only [weight,Nat.add_sub_cancel]
  field_simp

/-- Every finite weighted load sum is bounded with constant one, since loadCoeff
is already normalized by the area of the angular cell. -/
theorem loadMass_synthesis (hs : 4 ≤ s) (S : Finset FaceMode) (x : ScalarModes) :
    loadMass S (s+1) (synthesis s x) ≤ ‖x‖^2 := by
  let T := S ∪ S.image Neg.neg
  have sym : ∀ k ∈ T, -k ∈ T := by
    intro k hk
    rcases Finset.mem_union.mp hk with h|h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_union_left _ (by simpa using hj)
  apply le_trans (b := loadMass T (s+1) (synthesis s x))
  · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [loadMass_synthesis_eq hs sym]
  simpa [Real.norm_eq_abs,sq_abs] using lp.sum_rpow_le_norm_rpow (by norm_num) x T

/-- The two symmetric face sums together are bounded by the single spectral norm. -/
theorem loadMass_height (hs : 4 ≤ s) {S : Finset FaceMode}
    (sym : ∀ k ∈ S, -k ∈ S) (x : Spectral) :
    loadMass S (s+1) (height s false x) + loadMass S (s+1) (height s true x) ≤ ‖x‖^2 := by
  unfold height
  rw [loadMass_synthesis_eq hs sym,loadMass_synthesis_eq hs sym]
  have h : (∑ j ∈ Finset.univ ×ˢ S, x j ^ 2) ≤ ‖x‖^2 := by
    simpa [Real.norm_eq_abs,sq_abs] using
      lp.sum_rpow_le_norm_rpow (by norm_num) x (Finset.univ ×ˢ S)
  rw [Finset.sum_product,Fintype.sum_bool,add_comm] at h
  exact h

end Frequency
end PlasmaLean.Circular.Construction.Flow.Persist

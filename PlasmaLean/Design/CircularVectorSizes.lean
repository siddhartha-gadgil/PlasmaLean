/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCorrectionJet

/-! # Uniform size and tail bounds for the vector correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

private theorem absorb_vector {x A : ℝ} (hx : 1 ≤ x) (h : A ≤ x) :
    A*x^10 ≤ x^18 := by
  calc
    _ ≤ x*x^10 := mul_le_mul_of_nonneg_right h (pow_nonneg (zero_le_one.trans hx) _)
    _ = x^11 := by ring
    _ ≤ _ := pow_le_pow_right₀ hx (by norm_num)

theorem vector_sizes (M τ : ℝ) (hM : 2 ≤ M) (ht : |τ| ≤ M) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ {E : Plane → Plane} {X W : ℝ → Plane} {g ξ η : ℝ → ℝ},
      PlaneJet 258 k M W → Jet 264 6 k M g →
      PlaneJet 258 k M (fun t => fderiv ℝ E (X t) (1,0)) →
      PlaneJet 258 k M (fun t => fderiv ℝ E (X t) up) →
      Jet 0 0 1 ((1/(k:ℝ)^52)/(2*M)) ξ → Jet 0 0 1 ((1/(k:ℝ)^52)/(2*M)) η →
      Jet 258 0 k ((k:ℝ)^10) ξ → Jet 258 0 k ((k:ℝ)^10) η →
      let v := correction W ξ (fun x => g x * η x)
      (∀ t, ‖v t‖ ≤ 1/(k:ℝ)^52) ∧ Controlled ((k:ℝ)^276) v ∧
        Controlled ((k:ℝ)^276) (linearPart τ E X v) := by
  let A := 2*2^258*M
  let B := (1+2*2^258)*M
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (max A (B*A)))
  refine ⟨N,?_⟩
  intro k hk E X W g ξ η jw jg u w lx ly jx jy
  have h := hN.le.trans (show (N:ℝ) ≤ k by exact_mod_cast hk)
  simp only [max_le_iff] at h
  obtain ⟨big,ha,hb⟩ := h
  have lw : PlaneJet 0 1 M W :=
    ⟨jw.1.low (by norm_num) le_rfl,jw.2.low (by norm_num) le_rfl⟩
  have low := correction_jet le_rfl lw (jg.low (by norm_num) (by norm_num)) lx ly
  have high := correction_jet big jw (jg.drop big (by norm_num) (by norm_num) le_rfl) jx jy
  refine ⟨fun t => (low.size t).trans_eq ?_,high.controlled big (absorb_vector big ha),
    (high.linear big u w ht).controlled big ?_⟩
  · have mp : 0 < M := by linarith
    rw [pow_zero,mul_one,mul_div_cancel₀ _ (by positivity)]
  · rw [← mul_assoc]
    exact absorb_vector big hb

end CircleEquation
end PlasmaLean.Circular.Construction.Flow

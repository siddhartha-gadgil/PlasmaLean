/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.AmplitudeOrbit

/-! # Transport of mirror births and coverage under positive field scaling -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Contract
open Set MeasureTheory PlasmaLean.Fields PlasmaLean.Kinetic.GCLittlejohn

variable {L : ℝ} {B : Space → Space}

/-- Preserve the parallel velocity and the product of moment and field strength. -/
def rescaleBirth (L : ℝ) (b : GCBirth) : GCBirth := (b.1,b.2.1,b.2.2/L)

def rescaleBirthHomeomorph (hL : 0 < L) : GCBirth ≃ₜ GCBirth where
  toFun := rescaleBirth L
  invFun := fun b => (b.1,b.2.1,b.2.2*L)
  left_inv := by intro b; simp [rescaleBirth,div_mul_cancel₀ _ hL.ne']
  right_inv := by intro b; simp [rescaleBirth,mul_div_cancel_right₀ _ hL.ne']
  continuous_toFun := by unfold rescaleBirth; fun_prop
  continuous_invFun := by fun_prop

theorem BirthCoverage.rescale {ν : Measure GCBirth} {s V : Set GCBirth} {f : ℝ}
    (h : BirthCoverage ν s V f) (hL : 0 < L) :
    BirthCoverage (ν.map (rescaleBirth L)) (rescaleBirth L '' s) (rescaleBirth L '' V) f := by
  have e : MeasurableEmbedding (rescaleBirth L) := (rescaleBirthHomeomorph hL).measurableEmbedding
  have m (U : Set GCBirth) : ν.map (rescaleBirth L) (rescaleBirth L '' U) = ν U := by
    rw [e.map_apply, preimage_image_eq U e.injective]
  refine ⟨e.measurableSet_image.mpr h.reference_measurable,
    e.measurableSet_image.mpr h.covered_measurable, image_mono h.subset, ?_, ?_,
    h.fraction_pos,h.fraction_le_one,?_⟩
  · rw [m]; exact h.finite
  · rw [measureReal_def,m]; exact h.reference_pos
  · rw [measureReal_def,measureReal_def,m,m]; exact h.mass_le

theorem regularMirrorBirth_rescale (hL : 0 < L) {x : Space} {h : ℝ} :
    RegularMirrorBirth (L • B) x (L*h) ↔ RegularMirrorBirth B x h := by
  have norm (y : Space) : ‖(L • B) y‖ = L * ‖B y‖ := by
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hL]
  have ne (y : Space) : (L • B) y ≠ 0 ↔ B y ≠ 0 := by
    simp [hL.ne']
  have neg (a : ℝ) : L*a < 0 ↔ a < 0 := by
    simpa using (mul_lt_mul_iff_right₀ hL : L*a < L*0 ↔ a < 0)
  simp only [RegularMirrorBirth,amplitude_bhat B hL,norm,ne,mul_right_inj' hL.ne',
    mul_lt_mul_iff_right₀ hL,deriv_const_mul_field,neg,
    mul_pos_iff_of_pos_left hL]

theorem rescaleBirth_energy (hL : 0 < L) (B : Space → Space) (m : ℝ) (b : GCBirth) :
    hamiltonian m (rescaleBirth L b).2.2 (L • B) (rescaleBirth L b).1 (rescaleBirth L b).2.1 =
      hamiltonian m b.2.2 B b.1 b.2.1 := by
  simp only [hamiltonian,rescaleBirth,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hL,
    ← mul_assoc,div_mul_cancel₀ _ hL.ne']

theorem trappedReference_rescale (hL : 0 < L) (B : Space → Space) (m : ℝ)
    (S : Set GCBirth) (energy pitch : Set ℝ) :
    trappedReference (L • B) m (rescaleBirth L '' S) energy ((fun x => x/L) '' pitch) =
      rescaleBirth L '' trappedReference B m S energy pitch := by
  have mem (b : GCBirth) : rescaleBirth L b ∈
      trappedReference (L • B) m (rescaleBirth L '' S) energy ((fun x => x/L) '' pitch) ↔
      b ∈ trappedReference B m S energy pitch := by
    have incl : rescaleBirth L b ∈ rescaleBirth L '' S ↔ b ∈ S := by
      change b ∈ rescaleBirth L ⁻¹' rescaleBirth L '' S ↔ _
      rw [preimage_image_eq S (show Function.Injective (rescaleBirth L) from
        (rescaleBirthHomeomorph hL).injective)]
    have pm (E : ℝ) : (b.2.2/L)/E ∈ (fun x => x/L) '' pitch ↔ b.2.2/E ∈ pitch := by
      rw [div_right_comm]
      simp only [mem_image,div_left_inj₀ hL.ne',exists_eq_right]
    have height (E : ℝ) : E/(b.2.2/L) = L*(E/b.2.2) := by
      rw [div_div_eq_mul_div,mul_comm E,← mul_div_assoc]
    simp only [trappedReference,mem_ofPred_eq,incl,rescaleBirth_energy hL]
    simp only [rescaleBirth,div_pos_iff_of_pos_right hL,pm,height,regularMirrorBirth_rescale hL]
  ext y
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := h.1
    exact ⟨b,(mem b).mp h,rfl⟩
  · rintro ⟨b,hb,rfl⟩
    exact (mem b).mpr hb

end PlasmaLean.Contract

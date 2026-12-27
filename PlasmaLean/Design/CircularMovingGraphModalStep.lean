/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphTerminalTime

/-! # A self-consistent absorbing flight with an exact energy identity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open Set MeasureTheory Fields
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type*} [MeasurableSpace X] {μ : Measure X} {q m : X → ℝ}
  {U : Set Space} {h R : ℝ} {B : Space → Space} {ψ : Space → V}
  {p v : X → V → ℝ → Space} {x₀ v₀ : X → Space}

/-- The start measure may contain species with different masses and opposite
charges. The potential is the average of the incoming charge and the surviving
charge. Kinetic energy on the left includes every particle at its stopping time.
The only regularity needed at first contact is almost sure regularity at each
fixed value of the modal potential. -/
theorem modal_step (op : IsOpen U) (ph : 0 ≤ h)
    (s : Differentiable ℝ ψ) (van : ∀ y ∈ frontier U, ψ y = 0)
    (bd : ∀ y ∈ U, ‖ψ y‖ ≤ R)
    (iq : Integrable q μ) (ik : Integrable (fun x => kinetic (m x) (v₀ x)) μ)
    (i₀ : AEStronglyMeasurable (fun x => ψ (x₀ x)) μ) (start : ∀ᵐ x ∂μ, x₀ x ∈ U)
    (cp : ∀ᵐ x ∂μ, ContinuousOn (Function.uncurry (p x)) (univ ×ˢ Icc 0 h))
    (meas : ∀ z, AEStronglyMeasurable (fun x => killedMoment U h ψ (p x) z) μ)
    (reg : ∀ z, ∀ᵐ x ∂μ, RegularPath U h (p x z))
    (dr : ∀ z, ∀ᵐ x ∂μ, Driven B ψ z (m x) (q x) (p x z) (v x z) h ∧
      Continuous (p x z) ∧ p x z 0 = x₀ x ∧ v x z 0 = v₀ x) :
    let a := ∫ x, q x • ψ (x₀ x) ∂μ
    let b := fun z => ∫ x, q x • killedMoment U h ψ (p x) z ∂μ
    let K := fun z x => kinetic (m x) (v x z (terminalTime U h (p x z)))
    ∃ z : V, z = center a (b z) ∧ Integrable (K z) μ ∧
      (∫ x, K z x ∂μ) + fieldEnergy (b z) =
        (∫ x, kinetic (m x) (v₀ x) ∂μ) + fieldEnergy a := by
  intro a b K
  have maj := iq.norm.mul_const |R|
  let A := fun x => q x • ψ (x₀ x)
  let D := fun z x => q x • killedMoment U h ψ (p x) z
  have iA : Integrable A μ := by
    refine maj.mono' (iq.aestronglyMeasurable.smul i₀) ?_
    filter_upwards [start] with x hx
    rw [show A x = q x • ψ (x₀ x) from rfl,norm_smul]
    exact mul_le_mul_of_nonneg_left ((bd _ hx).trans (le_abs_self _)) (norm_nonneg _)
  have dB (z : V) : ∀ᵐ x ∂μ, ‖D z x‖ ≤ ‖q x‖ * |R| := by
    refine .of_forall fun x => ?_
    unfold D
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold killedMoment
    split
    · next w => exact (bd _ (w h (right_mem_Icc.mpr ph))).trans (le_abs_self _)
    · simp
  have cb : Continuous b :=
    integral_killed_continuous op ph cp s.continuous van bd iq meas reg
  obtain ⟨z,hz,_,he⟩ := modal_fixed a b cb
    (fun z => norm_integral_le_of_norm_le maj (dB z))
  have iD : Integrable (D z) μ :=
    maj.mono' (iq.aestronglyMeasurable.smul (meas z)) (dB z)
  let ℓ := innerSL ℝ z
  have iW := ℓ.integrable_comp (iA.sub iD)
  have e : K z =ᵐ[μ] (fun x => ℓ (A x - D z x) + kinetic (m x) (v₀ x)) := by
    filter_upwards [dr z,start] with x dx hx
    obtain ⟨d,c,e₀,e₁⟩ := dx
    have w := d.stopped_energy s van op ph c (e₀.symm ▸ hx)
    rw [e₀,e₁] at w
    exact sub_eq_iff_eq_add.mp w
  refine ⟨z,hz,(iW.add ik).congr e.symm,?_⟩
  rw [integral_congr_ae e]
  erw [integral_add iW ik,ℓ.integral_comp_comm (iA.sub iD),integral_sub iA iD]
  change ⟪z,a - b z⟫ + _ + _ = _
  rw [add_comm ⟪z,a - b z⟫,add_assoc,he]
end PlasmaLean.Circular.Construction.Flow.Persist.Bath

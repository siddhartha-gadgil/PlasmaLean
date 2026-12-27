/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphSurvivorCharge

/-! # The free energy change of each species in a common field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open Set MeasureTheory Fields
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B : Space → Space} {ψ : Space → V} {m q T b h : ℝ}
  {K : ℝ × ℝ → Space} {U : Set Space} {A : Set (ℝ × ℝ)}
  {N : ℝ × ℝ → Space} {J : ℝ × ℝ → ℝ} {w : ExitChart U K A}


variable {f : PhasePoint → ℝ} {R : ℝ}

/-- Only actual particle integrals occur. The fixed Maxwellian reference
terms can be added on both sides independently of the step. -/
structure FiniteGas (U : Set Space) (T b m : ℝ) (f : PhasePoint → ℝ) : Prop where
  reference : 0 < b
  nonneg : ∀ x, 0 ≤ f x
  mass : IntegrableOn f (launch U) phaseVolume
  cost : IntegrableOn (fun x => thermal T b m (f x) x.2) (launch U) phaseVolume

namespace ModalFlow
variable (F : ModalFlow B ψ m q) (z : V)

def outgoing (U : Set Space) (K : ℝ × ℝ → Space) (A : Set (ℝ × ℝ))
    (N : ℝ × ℝ → Space) (J : ℝ × ℝ → ℝ) (T b h : ℝ) (f : PhasePoint → ℝ) :=
  ∫ p in F.exitPiece z U K A h, F.wallThermal z K N J T b f p ∂phaseVolume

theorem free_split (a : w.Outward N J) (c : ContDiff ℝ 1 B) (s : ContDiff ℝ 2 ψ)
    (van : ∀ y ∈ frontier U, ψ y = 0) (bd : ∀ y ∈ U, ‖ψ y‖ ≤ R)
    (ph : 0 ≤ h) (pt : 0 < T) (i : FiniteGas U T b m f) :
    let g := F.survivors z U h f
    FiniteGas U T b m g ∧
    IntegrableOn (F.wallThermal z K N J T b f) (F.exitPiece z U K A h) phaseVolume ∧
    free T b m U g + F.outgoing z U K A N J T b h f =
      free T b m U f + ⟪z, chargeMoment ψ U q f - chargeMoment ψ U q g⟫ := by
  intro g
  have ig : IntegrableOn g (launch U) phaseVolume :=
    (F.mass_split z a c s ph i.mass).1.integrableOn
  obtain ⟨i₀,c₀⟩ := charge_integral w.op s.continuous bd q z i.mass
  obtain ⟨i₁,c₁⟩ := charge_integral w.op s.continuous bd q z ig
  obtain ⟨i₂,iw,eq⟩ := F.charged_split z a c s van ph pt i.reference i.nonneg
    (i.cost.add i₀)

  have i₃ : IntegrableOn (fun x => thermal T b m (g x) x.2) (launch U) phaseVolume := by
    apply (i₂.integrableOn.sub i₁).congr_fun _ (measurable_fst w.op.measurableSet)
    intro x _
    exact add_sub_cancel_right _ _
  have ng : ∀ x, 0 ≤ g x := fun x => indicator_nonneg (fun y _ => i.nonneg y) _
  refine ⟨⟨i.reference,ng,ig,i₃⟩,iw,?_⟩
  have zero (x : PhasePoint) (hx : x ∉ launch U) :
      charged ψ z T b m q (g x) x = 0 := by
    rw [show g x = 0 from F.survivors_support z f ph hx,charged_zero]
  let e := setIntegral_eq_integral_of_forall_compl_eq_zero zero (μ := phaseVolume)
  erw [← e,integral_add i₃ i₁,integral_add i.cost i₀,c₀,c₁] at eq
  rw [inner_sub_right]
  unfold free outgoing
  linarith only [eq]

end ModalFlow
end PlasmaLean.Circular.Construction.Flow.Persist.Bath

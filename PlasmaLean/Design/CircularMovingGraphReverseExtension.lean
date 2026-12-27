/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphReversePhysical

/-! # Reversible full-space extensions of local Lorentz flights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Liouville
open Set MeasureTheory Lorentz Fields Construction.Flow.Persist Vacuum

variable {B : Space → Space} {K W : Set Space} {L : ℝ}

/-- The extension is chosen independently of the charge and mass, and
agrees with the dilated vacuum field on the prescribed protected region. -/
theorem reversible_extension (vac : VacuumField W B) (cp : IsCompact K)
    (sub : K ⊆ W) (pl : 0 < L) :
    ∃ F : Space → Space, EqOn F (fun x => B (L⁻¹ • x)) ((fun x => L • x) '' K) ∧
      ContDiff ℝ 1 (cartField F) ∧ ∀ k : ℝ, ∃ φ, ReversibleFlow k (cartField F) φ := by
  obtain ⟨G,c,kg,eq⟩ := CurvedFace.cut_regular cp vac.isOpen sub le_rfl vac.contDiffOn
  let F := fun x : Space => G (L⁻¹ • x)
  refine ⟨F,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    simp only [F,inv_smul_smul₀ pl.ne']
    exact (eq x hx).self_of_nhds
  let e : Vec3 ≃L[ℝ] Space := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have cf : ContDiff ℝ 1 F :=
    (c.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp (by fun_prop)
  have ch : ContDiff ℝ 1 (cartField F) := e.symm.contDiff.comp (cf.comp e.contDiff)
  refine ⟨ch,?_⟩
  intro k
  obtain ⟨M,b⟩ := kg.exists_bound_of_continuous c.continuous
  apply reversible_flow k ch (M := ‖e.symm.toContinuousLinearMap‖ * M)
  intro x
  exact (e.symm.toContinuousLinearMap.le_opNorm (F (e x))).trans
    (mul_le_mul_of_nonneg_left (b (L⁻¹ • e x)) (norm_nonneg _))

theorem reversible_dilate (vac : VacuumField W B) (cp : IsCompact K)
    (sub : K ⊆ W) (pl : 0 < L) (k : ℝ) :
    ∃ F φ, EqOn F (fun x => B (L⁻¹ • x)) ((fun x => L • x) '' K) ∧
      ReversibleFlow k (cartField F) φ := by
  obtain ⟨F,e,_,g⟩ := reversible_extension vac cp sub pl
  obtain ⟨φ,f⟩ := g k
  exact ⟨F,φ,e,f⟩

end PlasmaLean.Circular.Liouville

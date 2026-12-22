/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallReferencePair
public import PlasmaLean.Design.CircularWallSeam

/-! # The physical reference pairing of the vacuum branch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


open Metric Stress PhaseData
open scoped Classical

theorem CurvedStack.vacuum_pairing {R z S w : ℝ → ℝ → ℝ} {V : Set Space}
    {F G : Space → Space} {L μ p q H x b : ℝ}
    (s : CurvedStack R z S w V F G L μ p q H x b)
    (ak : AnalyticOnNhd ℝ (torusMap S w) univ) :
    let K := torusMap S w
    ∃ (δ : ℝ) (W : Space → Space), 0 < δ ∧
      let U := thickening δ (range K)
      VacuumField U (L • W) ∧
      (∀ φ, meridional K (L • W) φ = L*(2*π*b)) ∧
      (∃ t r : ℝ, 0 < r ∧ L^2*t = μ*(q-H) ∧
        ∃ tr : WindingTrace K (G ∘ K) t x r b, ∀ y, W (K y) = tr.X y) ∧
      Equilibrium (core S w ∪ U) μ
        ((core R z).piecewise (fun _ => p) ((core S w).piecewise (fun _ => q) (fun _ => H)))
        ((core R z).piecewise F ((core S w).piecewise (L • G) (L • W))) ∧
      ∃ e : BoxPoint ≃L[ℝ] Space, MeasurePreserving e volume volume ∧
      ∀ (h : ℝ) (P Q : BoxPoint → Space) (Z Z' : BoxPoint → BoxPoint),
        Joins h U (fun y => K y.2) P → Joins h U (fun y => K y.2) Q →
        BoxFlux h Z → BoxFlux h Z' → SameCuts h Z Z' →
        InjOn P (openCell h) →
        ∀ (B X : Space → Space) (J : Space → ℝ),
        (∀ y ∈ openCell h, fderiv ℝ P y (Z y) = boxJac e P y • (L • W) (P y)) →
        (∀ y ∈ openCell h, fderiv ℝ Q y (Z' y) = boxJac e P y • J (P y) • B (P y)) →
        (∀ y ∈ openCell h, X (P y) = (L • W) (Q y)) →
        (∫ y in P '' cutBox h, J y * inner ℝ (B y) (X y)) =
          ∫ y in P '' cutBox h, ‖(L • W) y‖^2 := by
  obtain ⟨δ,W,pd,vac,per,trace,eq,compare⟩ := s.cut_pairing ak
  obtain ⟨e,pres⟩ := box_equiv
  refine ⟨δ,W,pd,vac,per,trace,eq,e,pres,?_⟩
  intro h P Q Z Z' jp jq wz wz' cuts inj B X J ref mov idX
  have sub : openCell h ⊆ cutBox h :=
    Set.prod_mono Ioo_subset_Icc_self (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have reg (y) (hy : y ∈ openCell h) := (jp.cp y (sub hy)).differentiableAt one_ne_zero
  rw [setIntegral_congr_set (seam_null jp.cp),setIntegral_congr_set (f := fun y => ‖(L • W) y‖^2)
    (seam_null jp.cp)]
  exact reference_pair pres reg inj ref mov idX (compare h P Q Z Z' jp jq wz wz' cuts).symm

end PlasmaLean.Circular.Construction.Flow.Persist

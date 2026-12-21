/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellCorrected
public import PlasmaLean.Design.CircularStressStack

/-! # Distributional magnetic balance with only the outer pressure equation outstanding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open Stress PhaseData
open scoped Classical RealInnerProductSpace

def TwoFaces (R z S w : ℝ → ℝ → ℝ) (V : Set Space) (F G W : Space → Space)
    (μ p q r ε : ℝ) :=
  let K := torusMap S w
  ∃ (δ : ℝ) (H : Space → Space), 0 < δ ∧
    let U := thickening δ (range K)
    let B := (core R z).piecewise F ((core S w).piecewise G H)
    StackDomains R z S w domain V U ∧
    VacuumField domain F ∧ VacuumField V G ∧ VacuumField U H ∧
    ZeroPeriod K H ∧ (∀ y, ∃ v, fderiv ℝ K y v = H (K y)) ∧
    (∀ y v, ⟪H (K y),fderiv ℝ K y v⟫ = ⟪W (K y),fderiv ℝ K y v⟫) ∧
    (∀ y, ‖H (K y) - W (K y)‖ < ε ∧
      |‖H (K y)‖^2 - (‖G (K y)‖^2 + 2*μ*(q-r))| < ε) ∧
    WeakSolenoidal (core S w ∪ U) B ∧
    ((∀ y, ‖H (K y)‖^2 = ‖G (K y)‖^2 + 2*μ*(q-r)) →
      Equilibrium (core S w ∪ U) μ
        ((core R z).piecewise (fun _ => p) ((core S w).piecewise (fun _ => q) (fun _ => r))) B)

theorem two_faces {R z S w : ℝ → ℝ → ℝ} {V : Set Space} {F G W : Space → Space}
    {μ p q r ε L : ℝ}
    (reg : ∀ U, range (torusMap S w) ⊆ U → StackDomains R z S w domain V U)
    (vf : VacuumField domain F) (vg : VacuumField V (L • G))
    (tf : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = F (torusMap R z y))
    (tgi : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = (L • G) (torusMap R z y))
    (tgo : ∀ y, ∃ v, fderiv ℝ (torusMap S w) y v = (L • G) (torusMap S w y))
    (pm : 0 < μ)
    (ji : ∀ y, ‖(L • G) (torusMap R z y)‖^2 = ‖F (torusMap R z y)‖^2 + 2*μ*(p-q))
    (fix : Corrected (torusMap S w) G W L (2*μ*(q-r)) ε) :
    TwoFaces R z S w V F (L • G) (L • W) μ p q r ε := by
  obtain ⟨δ,H,pd,vh,zero,th,dual,bd⟩ := fix
  have d := reg _ (self_subset_thickening pd _)
  refine ⟨δ,H,pd,d,vf,vg,vh,zero,th,dual,bd,?_,stack_balance d vf vg vh tf tgi tgo th pm ji⟩
  refine weak_stack d vf.isOpen vg.isOpen vh.isOpen
    (vf.contDiffOn.of_le (by norm_num)) (vg.contDiffOn.of_le (by norm_num))
    (vh.contDiffOn.of_le (by norm_num)) vf.div_eq_zero vg.div_eq_zero vh.div_eq_zero ?_ ?_
  · intro y
    obtain ⟨s,hs⟩ := tf y
    obtain ⟨t,ht⟩ := tgi y
    exact ⟨s-t,by rw [map_sub,hs,ht]⟩
  intro y
  obtain ⟨s,hs⟩ := tgo y
  obtain ⟨t,ht⟩ := th y
  exact ⟨s-t,by rw [map_sub,hs,ht]⟩

end Persist

end PlasmaLean.Circular.Construction.Flow

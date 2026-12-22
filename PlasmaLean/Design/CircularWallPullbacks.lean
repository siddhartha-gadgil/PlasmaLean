/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPiola

/-! # Continuous Piola fluxes and the physical cross pairing -/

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

def FluxTests (h : ℝ) (W : BoxPoint → BoxPoint) :=
  ∀ u : BoxPoint → ℝ, Angles u → (∀ x ∈ cutBox h, ContDiffAt ℝ 1 u x) →
    (∫ x in cutBox h, fderiv ℝ u x (W x)) = 0

def PullbackPair (P Q : BoxPoint → Space) (Y B : Space → Space) (J : Space → ℝ) :=
  ∃ W Z : BoxPoint → BoxPoint, ContinuousOn W (cutBox 1) ∧ ContinuousOn Z (cutBox 1) ∧
    (∀ p ∈ cutBox 1, fderiv ℝ P p (W p) = boxJac cartEquiv P p • Y (P p)) ∧
    (∀ p ∈ cutBox 1, fderiv ℝ Q p (Z p) = boxJac cartEquiv P p • J (P p) • B (P p)) ∧
    (FluxTests 1 W → FluxTests 1 Z → SameCuts 1 W Z →
      ∀ X : Space → Space, (∀ p ∈ openCell 1, X (P p) = Y (Q p)) →
        (∫ y in P '' cutBox 1, J y * inner ℝ (B y) (X y)) =
          ∫ y in P '' cutBox 1, ‖Y y‖^2)

theorem pullbacks {K F : Map3} {t x r b : ℝ} {Ω : Set Space} {Y : Space → Space}
    {P Q : BoxPoint → Space} (tr : WindingTrace K F t x r b)
    (ak : AnalyticOnNhd ℝ K univ) (L : ℝ) (trace : ∀ q, Y (K q) = L • tr.X q)
    (vac : VacuumField Ω Y) (jp : Joins 1 Ω (fun p => K p.2) P)
    (jq : Joins 1 Ω (fun p => K p.2) Q) (mp : MapsTo P (cutBox 1) Ω)
    (inj : InjOn P (openCell 1))
    (nz : ∀ p ∈ cutBox 1, 0 < boxJac cartEquiv P p)
    (nq : ∀ p ∈ cutBox 1, boxJac cartEquiv Q p ≠ 0)
    {B : Space → Space} {J : Space → ℝ}
    (cb : ContinuousOn B (P '' cutBox 1)) (cj : ContinuousOn J (P '' cutBox 1)) :
    PullbackPair P Q Y B J := by
  have cp : ContinuousOn P (cutBox 1) := fun p hp => (jp.cp p hp).continuousAt.continuousWithinAt
  have jac : ContinuousOn (boxJac cartEquiv P) (cutBox 1) := by
    have d : ContinuousOn (fderiv ℝ P) (cutBox 1) :=
      fun p hp => ((jp.cp p hp).continuousAt_fderiv one_ne_zero).continuousWithinAt
    exact (ContinuousLinearMap.continuous_det.comp_continuousOn
      ((continuousOn_const (c := cartEquiv.symm.toContinuousLinearMap)).clm_comp d)).abs
  obtain ⟨W,cw,ref⟩ := pull_flux jp.cp (fun p hp => (nz p hp).ne')
    (jac.smul (vac.contDiffOn.continuousOn.comp cp mp))
  obtain ⟨Z,cz,mov⟩ := pull_flux jq.cp nq (jac.smul
    ((cj.comp cp (mapsTo_image P _)).smul (cb.comp cp (mapsTo_image P _))))
  refine ⟨W,Z,cw,cz,ref,mov,?_⟩
  intro fw fz cuts X idX
  have eq := vacuum_cuts tr ak L trace vac jp jq ⟨cw,fw⟩ ⟨cz,fz⟩ cuts
  have sub : openCell 1 ⊆ cutBox 1 :=
    Set.prod_mono Ioo_subset_Icc_self (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have reg (y) (hy : y ∈ openCell 1) := (jp.cp y (sub hy)).differentiableAt one_ne_zero
  rw [setIntegral_congr_set (seam_null jp.cp),setIntegral_congr_set (f := fun y => ‖Y y‖^2)
    (seam_null jp.cp)]
  exact reference_pair cart_preserves reg inj (fun p hp => ref p (sub hp))
    (fun p hp => mov p (sub hp)) idX eq.symm

end Persist

end PlasmaLean.Circular.Construction.Flow

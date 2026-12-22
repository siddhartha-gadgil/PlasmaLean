/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallAnnulusBound

/-! # Finite angular tests on a thin plasma annulus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


open PhaseData Metric Filter Topology


namespace CurvedFace

private theorem annulus_one (j : CurvedFace) {G : Plane → ℂ} (g : j.Detects G)
    {η : ℝ} (pη : 0 < η) :
    ∃ V : Set Space, IsOpen V ∧ range j.toTestFace.map ⊆ V ∧
    ∀ i : CurvedFace, range j.toTestFace.map ⊆ closure (middleDomain j i) →
      range i.toTestFace.map ⊆ closure (middleDomain j i) → IsCompact (closure (middleDomain j i)) →
      closure (middleDomain j i) ⊆ V →
      ∃ δ : ℝ, 0 < δ ∧ ∀ (Φ : ℝ → Space ≃ₜ Space) (L E : ℝ), AnnulusMotion j i Φ L E →
        massAt i Φ ≤ δ*E → ‖j.observe Φ G‖^2 ≤ η*E := by
  obtain ⟨A,B,a,b,e⟩ := g
  let c := ((2*π)⁻¹)^2
  have pc : 0 < c := by unfold c; positivity
  have single (F : Space → Space) (test : ClosedTest (range j.toTestFace.map) F) :
      ∃ V : Set Space, IsOpen V ∧ range j.toTestFace.map ⊆ V ∧
      ∀ D : Set Space, IsCompact (closure D) → closure D ⊆ V →
      ClosedTest (closure D) F ∧ (∫ x in D, ‖F x‖^2) ≤ η/(8*c) := by
    obtain ⟨Ω,op,sub,cf,curl⟩ := test
    obtain ⟨V,ov,sv,inc,bd⟩ := j.small_test op sub cf.continuousOn (by positivity : 0 < η/(8*c))
    refine ⟨V,ov,sv,?_⟩
    intro D cp hd
    have int := ((cf.continuousOn.mono (hd.trans inc)).norm.pow 2).integrableOn_compact
      (μ := volume) cp
    exact ⟨⟨Ω,op,hd.trans inc,cf,curl⟩,(setIntegral_mono_set int
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall subset_closure)).trans
      (bd _ hd cp).le⟩
  obtain ⟨V,ov,sv,va⟩ := single A a
  obtain ⟨W,ow,sw,wb⟩ := single B b
  refine ⟨V ∩ W,ov.inter ow,subset_inter sv sw,?_⟩
  intro i sub far cp hd
  obtain ⟨ta,ia⟩ := va _ cp (hd.trans inter_subset_left)
  obtain ⟨tb,ib⟩ := wb _ cp (hd.trans inter_subset_right)
  obtain ⟨M,pm,bd⟩ := j.annulus_bound i ta tb sub far e
  refine ⟨η/(2*M),by positivity,?_⟩
  intro Φ L E m small
  apply (bd Φ L E m).trans
  apply (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add ia ib) (by positivity : 0 ≤ 2*c)) m.nonneg)
    (mul_le_mul_of_nonneg_left small pm.le)).trans
  exact le_of_eq (by field_simp; ring)

theorem annulus_low (j : CurvedFace) (S : Finset FaceMode) {η : ℝ} (pη : 0 < η) :
    ∃ V : Set Space, IsOpen V ∧ range j.toTestFace.map ⊆ V ∧
    ∀ i : CurvedFace, range j.toTestFace.map ⊆ closure (middleDomain j i) →
      range i.toTestFace.map ⊆ closure (middleDomain j i) → IsCompact (closure (middleDomain j i)) →
      closure (middleDomain j i) ⊆ V →
      ∃ δ : ℝ, 0 < δ ∧ ∀ (Φ : ℝ → Space ≃ₜ Space) (L E : ℝ), AnnulusMotion j i Φ L E →
        massAt i Φ ≤ δ*E → j.SmallModes Φ S (η*E) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨V,op,sub,one⟩ := j.annulus_one j.speed_form pη
    refine ⟨V,op,sub,?_⟩
    intro i near far cp hd
    obtain ⟨δ,pd,h⟩ := one i near far cp hd
    exact ⟨δ,pd,fun Φ L E m small => ⟨h Φ L E m small,by simp⟩⟩
  | @insert k S _ ih =>
    obtain ⟨V,ov,sv,old⟩ := ih
    obtain ⟨W,ow,sw,one⟩ := j.annulus_one (j.wave_form k) pη
    refine ⟨V ∩ W,ov.inter ow,subset_inter sv sw,?_⟩
    intro i near far cp hd
    obtain ⟨δ,pd,h⟩ := old i near far cp (hd.trans inter_subset_left)
    obtain ⟨d,p,g⟩ := one i near far cp (hd.trans inter_subset_right)
    refine ⟨min δ d,lt_min pd p,?_⟩
    intro Φ L E m small
    obtain ⟨mean,w⟩ := h Φ L E m
      (small.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) m.nonneg))
    refine ⟨mean,?_⟩
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact g Φ L E m (small.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) m.nonneg))
    exact w l hl

end CurvedFace
end PlasmaLean.Circular.Construction.Flow.Persist

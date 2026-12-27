/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallLoadDirection

/-! # Wall estimates for independent continuous normal heights -/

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


open PhaseData
namespace CurvedFace
private theorem loadVacuum_one (j : CurvedFace) {G : Plane → ℂ} (g : j.Detects G)
    {η : ℝ} (pη : 0 < η) :
    ∃ V : Set Space, IsOpen V ∧ range j.toTestFace.map ⊆ V ∧
    ∀ D : Set Space, IsCompact (closure D) → closure D ⊆ V →
    ∀ (Φ : Plane → ℝ) (L R : ℝ), Continuous Φ → 0 < L → 0 ≤ R →
    (∀ A, ClosedTest (closure D) A → (j.loadResponse Φ L A)^2 ≤ R * ∫ x in D, ‖A x‖^2) →
    ‖j.loadObserve Φ G‖^2 ≤ η*normalizeCost L R := by
  obtain ⟨A,B,a,b,e⟩ := g
  let c := ((2*π)⁻¹)^2
  have pc : 0 < c := by unfold c; positivity
  have single (F : Space → Space) (test : ClosedTest (range j.toTestFace.map) F) :
      ∃ V : Set Space, IsOpen V ∧ range j.toTestFace.map ⊆ V ∧
      ∀ D : Set Space, IsCompact (closure D) → closure D ⊆ V →
      ClosedTest (closure D) F ∧ (∫ x in D, ‖F x‖^2) ≤ η/(2*c) := by
    obtain ⟨Ω,op,sub,cf,curl⟩ := test
    obtain ⟨V,ov,sv,inc,bd⟩ := j.small_test op sub cf.continuousOn (by positivity : 0 < η/(2*c))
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
  intro D cp hd Φ L R cf pl hr test
  obtain ⟨ta,ia⟩ := va _ cp (hd.trans inter_subset_left)
  obtain ⟨tb,ib⟩ := wb _ cp (hd.trans inter_subset_right)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pl)
  rw [j.loadComplex_action cf a b e L]
  have ha := (test A ta).trans (mul_le_mul_of_nonneg_left ia hr)
  have hb := (test B tb).trans (mul_le_mul_of_nonneg_left ib hr)
  apply (mul_le_mul_of_nonneg_left (add_le_add ha hb) (sq_nonneg c)).trans
  unfold normalizeCost
  change _ ≤ L^2 * (η * (c * R / L^2))
  exact le_of_eq (by field_simp; ring)

theorem loadVacuum_low (j : CurvedFace) (S : Finset FaceMode) {η : ℝ} (pη : 0 < η) :
    ∃ V : Set Space, IsOpen V ∧ range j.toTestFace.map ⊆ V ∧
    ∀ D : Set Space, IsCompact (closure D) → closure D ⊆ V →
    ∀ (Φ : Plane → ℝ) (L R : ℝ), Continuous Φ → 0 < L → 0 ≤ R →
    (∀ A, ClosedTest (closure D) A → (j.loadResponse Φ L A)^2 ≤ R * ∫ x in D, ‖A x‖^2) →
    j.loadSmallModes Φ S (η*normalizeCost L R) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨V,op,sub,one⟩ := j.loadVacuum_one j.speed_form pη
    refine ⟨V,op,sub,?_⟩
    exact fun D cp hd Φ L R cf pl hr test => ⟨one D cp hd Φ L R cf pl hr test,by simp⟩
  | @insert k S _ ih =>
    obtain ⟨V,ov,sv,old⟩ := ih
    obtain ⟨W,ow,sw,one⟩ := j.loadVacuum_one (j.wave_form k) pη
    refine ⟨V ∩ W,ov.inter ow,subset_inter sv sw,?_⟩
    intro D cp hd Φ L R cf pl hr test
    obtain ⟨mean,w⟩ := old D cp (hd.trans inter_subset_left) Φ L R cf pl hr test
    refine ⟨mean,?_⟩
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact one D cp (hd.trans inter_subset_right) Φ L R cf pl hr test
    exact w l hl

end CurvedFace
end Persist
end PlasmaLean.Circular.Construction.Flow

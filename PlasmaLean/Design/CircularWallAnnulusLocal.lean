/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallAnnulusMotion

/-! # A local flux estimate at the inner annulus boundary -/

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

theorem annulus_local (j i : CurvedFace) (oj : j.Outward (core j.R j.z))
    (off : Disjoint (range i.toTestFace.map) (range j.toTestFace.map)) :
    ∃ h B : ℝ, 0 < h ∧ 0 < B ∧ ∀ (Φ : ℝ → Space ≃ₜ Space) (L E : ℝ),
    AnnulusMotion j i Φ L E →
    DensityFlux (j.density (j.normalSpeed Φ)) j.toTestFace.map (j.Y ∘ j.toTestFace.map) B E 0 h := by
  have ck : IsClosed (range i.toTestFace.map) := i.emb.periodicTorus.isCompact_range_torusMap.isClosed
  obtain ⟨h,B,ph,pb,get⟩ := j.outward_cost oj ck off
  let c := ((2*π)⁻¹)^2
  have pc : 0 < c := by unfold c; positivity
  refine ⟨h,2*c*B,ph,by positivity,?_⟩
  intro Φ L E m U du F a per
  let D := middleDomain j i
  have op (k : CurvedFace) : IsOpen (core k.R k.z) :=
    k.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have md : MeasurableSet D := (op i).measurableSet.diff (op j).measurableSet
  have pr := get D (fun _ h => h.2) md F a.contDiff per
  let I := ∫ r in (0:ℝ)..h, cylinderFirst F r
  have scalar (R : ℂ →L[ℝ] ℝ) (le : ‖R‖ ≤ 1) :
      ∃ A, ClosedTest (range j.toTestFace.map) A ∧
        (∀ q, inner ℝ (j.Y (j.toTestFace.map q)) (A (j.toTestFace.map q)) =
          R (faceDir U (F 0) q)) ∧ (j.response Φ L A)^2 ≤ magneticCost Φ (L • j.Y) D * (B * I) := by
    obtain ⟨A,t,z,e,b⟩ := pr R le
    refine ⟨A,test_restrict t _,?_,?_⟩
    · intro q
      have eq := e q (U q)
      rw [du] at eq
      exact eq
    · have mf := (test_restrict t (closure D)).mem m.reg.1
      have bd := test_bound (m.reg.rate_mem m.path)
        (mf.mono_measure (Measure.restrict_mono subset_closure le_rfl))
      have vanish : i.innerResponse Φ L A = 0 := by
        have zero (q) := z _ (mem_range_self q)
        simp [innerResponse,surfaceRate,zero]
      rw [m.flux A (test_restrict t _),vanish,sub_zero] at bd
      exact bd.trans (mul_le_mul_of_nonneg_left b (by positivity))
  obtain ⟨A,ta,ea,xa⟩ := scalar Complex.reCLM (ContinuousLinearMap.opNorm_le_bound _
    zero_le_one (fun z => by simpa using Complex.abs_re_le_norm z))
  obtain ⟨B',tb,eb,xb⟩ := scalar Complex.imCLM (ContinuousLinearMap.opNorm_le_bound _
    zero_le_one (fun z => by simpa using Complex.abs_im_le_norm z))
  have eq := j.complex_action m.path (G := faceDir U (F 0)) ta tb
    (fun q => by rw [ea,eb]; exact (Complex.re_add_im _).symm) L
  rw [zero_mul,add_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right m.bound (bulk_first_le a.contDiff ph.le).1) (by positivity))
  change ‖j.observe Φ (faceDir U (F 0))‖^2 ≤ 2*c*B * (c * magneticCost Φ (L • j.Y) D / L^2 * I)
  have pl := m.pos
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pl)
  rw [eq]
  apply (mul_le_mul_of_nonneg_left (add_le_add xa xb) (sq_nonneg c)).trans
  exact le_of_eq (by field_simp; ring)

end CurvedFace
end PlasmaLean.Circular.Construction.Flow.Persist

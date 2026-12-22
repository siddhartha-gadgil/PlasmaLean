/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallAnnulusMotion

/-! # Annular response with a moving far boundary -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

namespace CurvedFace

theorem annulus_bound (j i : CurvedFace) {G : Plane → ℂ} {A B : Space → Space}
    (a : ClosedTest (closure (middleDomain j i)) A)
    (b : ClosedTest (closure (middleDomain j i)) B)
    (sub : range j.toTestFace.map ⊆ closure (middleDomain j i))
    (far : range i.toTestFace.map ⊆ closure (middleDomain j i))
    (e : ∀ q, G q = (inner ℝ (j.Y (j.toTestFace.map q)) (A (j.toTestFace.map q)) : ℝ) +
      (inner ℝ (j.Y (j.toTestFace.map q)) (B (j.toTestFace.map q)) : ℝ) * Complex.I) :
    ∃ M : ℝ, 0 < M ∧ ∀ (Φ : ℝ → Space ≃ₜ Space) (L E : ℝ),
      AnnulusMotion j i Φ L E →
      ‖j.observe Φ G‖^2 ≤ 2*((2*π)⁻¹)^2 *
        ((∫ x in middleDomain j i, ‖A x‖^2) + (∫ x in middleDomain j i, ‖B x‖^2)) * E +
        M * massAt i Φ := by
  let D := middleDomain j i
  let I := fun F : Space → Space => ∫ x in D, ‖F x‖^2
  let c := ((2*π)⁻¹)^2
  have pc : 0 < c := by unfold c; positivity
  have scalar (F : Space → Space) (t : ClosedTest (closure D) F) :
      ClosedTest (range j.toTestFace.map) F ∧ ∃ H : ℝ, 0 < H ∧
      ∀ (Φ : ℝ → Space ≃ₜ Space) (L E : ℝ), AnnulusMotion j i Φ L E →
        c^2 * (j.response Φ L F)^2 ≤ L^2 * (2*c*I F*E + 2*c^2*H*massAt i Φ) := by
    obtain ⟨U,op,inc,cf,curl⟩ := t
    obtain ⟨H,ph,farField⟩ := i.far_bound (A := F)
      (cf.continuousOn.comp_continuous i.ak.continuous (fun q => inc (far (mem_range_self q))))
    refine ⟨⟨U,op,sub.trans inc,cf,curl⟩,H,ph,?_⟩
    intro Φ L E m
    have test : ClosedTest (closure D) F := ⟨U,op,inc,cf,curl⟩
    have bd := test_bound (m.reg.rate_mem m.path)
      ((test.mem m.reg.1).mono_measure (Measure.restrict_mono subset_closure le_rfl))
    rw [m.flux F test] at bd
    let K := magneticCost Φ (L • j.Y) D
    change (j.response Φ L F - i.innerResponse Φ L F)^2 ≤ K * I F at bd
    have inner : (i.innerResponse Φ L F)^2 ≤ L^2 * H * massAt i Φ := farField Φ m.path L
    have both : (j.response Φ L F)^2 ≤ 2*(K*I F + L^2*H*massAt i Φ) := by
      nlinarith [sq_nonneg (j.response Φ L F - 2*i.innerResponse Φ L F)]
    have cost : c*K ≤ E*L^2 := (div_le_iff₀ (sq_pos_of_pos m.pos)).mp m.bound
    have pos : 0 ≤ I F := integral_nonneg (fun x => sq_nonneg _)
    apply (mul_le_mul_of_nonneg_left both (sq_nonneg c)).trans
    linarith only [mul_le_mul_of_nonneg_left cost (mul_nonneg pc.le pos)]
  obtain ⟨ta,H,ph,fa⟩ := scalar A a
  obtain ⟨tb,K,pk,fb⟩ := scalar B b
  refine ⟨2*c^2*(H+K),by positivity,?_⟩
  intro Φ L E m
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos m.pos)
  rw [j.complex_action m.path ta tb e L,mul_add]
  exact (add_le_add (fa Φ L E m) (fb Φ L E m)).trans_eq (by unfold I D c; ring)

end CurvedFace
end Persist

end PlasmaLean.Circular.Construction.Flow

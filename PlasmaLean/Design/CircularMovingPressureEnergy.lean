/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingMassShift
public import PlasmaLean.Design.CircularMovingAreaEnergy
public import PlasmaLean.Design.CircularMovingGramCompletion

/-! # Positive energy for the shifted pressure derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum
open scoped RealInnerProductSpace
open Newton




variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {i o : CurvedFace}


theorem totalEnergy_pos {h k : Label} (a : ShapeDerivative i o h k)
    (ch : Continuous h) (ck : Continuous k) (ph : Periodic h) (pk : Periodic k)
    (ne : ¬(h = 0 ∧ k = 0)) : 0 < totalEnergy a a := by
  have hi := weightedRow_nonneg i h
  have ho := weightedRow_nonneg o k
  have ha := a.magnetic_nonneg
  unfold totalEnergy
  by_contra! le
  exact ne ⟨weightedRow_definite i ch ph (by linarith),weightedRow_definite o ck pk (by linarith)⟩

theorem totalEnergy_load {h k r s : Label} (a : ShapeDerivative i o h k)
    (ch : Continuous h) (ck : Continuous k) (cr : Continuous r) (cs : Continuous s) :
    (weightedRow i h r + weightedRow o k s)^2 ≤
      (2 * (weightedRow i r r + weightedRow o s s)) * totalEnergy a a := by
  have hi := weightedRow_nonneg i h
  have ho := weightedRow_nonneg o k
  have ha := a.magnetic_nonneg
  have e₁ := (weightedRow_cauchy i ch cr).trans
    (mul_le_mul_of_nonneg_right (show weightedRow i h h ≤ totalEnergy a a from by
      unfold totalEnergy; linarith) (weightedRow_nonneg i r))
  have e₂ := (weightedRow_cauchy o ck cs).trans
    (mul_le_mul_of_nonneg_right (show weightedRow o k k ≤ totalEnergy a a from by
      unfold totalEnergy; linarith) (weightedRow_nonneg o s))
  nlinarith [sq_nonneg (weightedRow i h r - weightedRow o k s)]

def pressureForm (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (L M : X →L[ℝ] Y) : X →ₗ[ℝ] X →ₗ[ℝ] ℝ :=
  - (B.flip.comp (L - M).toLinearMap).flip

theorem pressureForm_apply (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (L M : X →L[ℝ] Y) (x z : X) :
    pressureForm B L M x z = - B x ((L - M) z) := rfl

theorem pressure_energy
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (L M : X →L[ℝ] Y)
    (h k : X → Label) (r s : Y → Label)
    (ch : ∀ x, Continuous (h x)) (ck : ∀ x, Continuous (k x))
    (scale : ℝ)
    (area : ∀ x y, B x y = scale * (weightedRow i (h x) (r y) + weightedRow o (k x) (s y)))
    (a : ∀ x, ShapeDerivative i o (h x) (k x))
    (rows : ∀ x, r (L x) = shapeRow i (h x) (a x).innerSide.Y (a x).shell.Y ∧
      s (L x) = shapeRow o (k x) (a x).shell.Y (a x).outside.Y)
    (shift : ∀ x, r (M x) = massShift i (h x) ∧ s (M x) = massShift o (k x))
    (ps : 0 < scale)
    (ph : ∀ x, Periodic (h x)) (pk : ∀ x, Periodic (k x))
    (faith : ∀ x, h x = 0 → k x = 0 → x = 0)
    (cr : ∀ y, Continuous (r y)) (cs : ∀ y, Continuous (s y)) :
    let A := pressureForm B L M
    (∀ x z, A x z = A z x) ∧ (∀ x, x ≠ 0 → 0 < A x x) ∧
    ∀ y, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (B x y)^2 ≤ C * A x x := by
  intro A
  have gram (x z) : A x z = scale * totalEnergy (a x) (a z) := by
    rw [show A x z = -B x ((L - M) z) from rfl,
      shifted_energy oi oo axis ci co nest B L M h k r s ch ck scale area a rows shift,neg_mul,neg_neg]
  refine ⟨?_,?_,?_⟩
  · intro x z
    have sym := weighted_symm oi oo axis ci co nest (fun x y => B x y) L h k r s ch ck
      scale area (fun x => ⟨a x,rows x⟩) x z
    have sm : B x (M z) = B z (M x) := by
      rw [area,area,(shift x).1,(shift x).2,(shift z).1,(shift z).2,
        massShift_symm i (ch x) (ch z),massShift_symm o (ck x) (ck z)]
    change -B x ((L - M) z) = -B z ((L - M) x)
    rw [sub_apply,sub_apply,map_sub,map_sub,sm,sym]
  · intro x nx
    rw [gram]
    exact mul_pos ps (totalEnergy_pos _ (ch x) (ck x) (ph x) (pk x)
      (fun e => nx (faith x e.1 e.2)))
  · intro y
    have ni := weightedRow_nonneg i (r y)
    have no := weightedRow_nonneg o (s y)
    refine ⟨scale * (2 * (weightedRow i (r y) (r y) + weightedRow o (s y) (s y))),by positivity,?_⟩
    intro x
    rw [gram,area,mul_pow]
    exact (mul_le_mul_of_nonneg_left (totalEnergy_load (a x) (ch x) (ck x) (cr y) (cs y))
      (sq_nonneg scale)).trans_eq (by ring)

end PlasmaLean.Circular.CoilControl.SmoothBoundary

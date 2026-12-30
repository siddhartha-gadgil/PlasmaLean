/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditShapeRange
public import PlasmaLean.Design.CircularMovingGraphIdealTrace

/-! # First-order elliptic and Gårding estimates, with a fixed finite low band -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ShapeAudit

open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PhaseData Stress Metric Persist RotationSeries
open Frequency CoilControl.SmoothBoundary CurvedFace ShapeDerivative TraceProduct
open scoped RealInnerProductSpace ContDiff

variable {i o : CurvedFace} {h k : Label} {K : Set Space} [CompactSpace ↥K]
  {n : ℕ} {μ : ℝ}

variable {r : ℕ}
open Frequency

namespace Region
variable (e : Region i o) {L M : Pair →L[ℝ] Pair}

/-- Adjacent-order estimate in the Sobolev coordinates. The term
‖down x‖ is exactly the H¹⁸ norm of the H¹⁹ input. -/
def OrderOne (L : Pair →L[ℝ] Pair) :=
  ∃ C : ℝ, 0 < C ∧ ∀ x, ‖L x‖ ≤ C*‖x‖ ∧ ‖x‖ ≤ C*(‖L x‖ + ‖down x‖)

/-- Negative first-order coercivity modulo a fixed low band.
The constants are independent of both trigonometric truncations. -/
def Garding (i o : CurvedFace) (L : Pair →L[ℝ] Pair) :=
  ∃ C N : ℝ, 0 < C ∧ 0 < N ∧ ∀ (S T : Finset FaceMode) (a b : FaceMode → ℂ)
    (x : Pair), (∀ q, facePoly S a q = (synthesis 19 x.1 q : ℂ)) →
    (∀ q, facePoly T b q = (synthesis 19 x.2 q : ℂ)) →
    modeMass S a + modeMass T b ≤ C * (-areaPair i o 1 x (L x)) +
      N * (LocalEnergy.lowMass N S a + LocalEnergy.lowMass N T b)

theorem garding (f : e.Rows L) : Garding i o L := by
  obtain ⟨C,N,pc,pn,g⟩ := LocalEnergy.trace_garding e.oi e.oo e.axis e.ci e.co e.nest
  refine ⟨C,N,pc,pn,?_⟩
  intro S T a b x ha hb
  have h (p) := synthesis_continuous (by norm_num : 4 ≤ 19) p
  rw [pairing_eq,one_mul,(f x).1,(f x).2,
    weighted_shape i (h _) (h _) (e.shape x).innerSide.cy.continuous (e.shape x).shell.cy.continuous,
    weighted_shape o (h _) (h _) (e.shape x).shell.cy.continuous (e.shape x).outside.cy.continuous]
  exact g S T a b _ _ (e.shape x) ha hb

theorem order_one (f : e.Rows L) : OrderOne L := by
  have shift (g : CurvedFace) : ∃ P : ScalarModes →L[ℝ] ScalarModes, ∀ x,
      synthesis 18 (P x) = massShift g (synthesis 18 x) := by
    obtain ⟨P,h⟩ := row_multiplier tr.row tr.faithful (fun q => 1-g.jump q)
      (fun y => by
        obtain ⟨z,hz⟩ := product_shift g (by norm_num : 4 ≤ 18) y
        exact ⟨z,fun q => congrFun hz q⟩)
    exact ⟨P,fun x => funext (h x)⟩
  obtain ⟨P,p⟩ := shift i
  obtain ⟨Q,q⟩ := shift o
  let U := P.prodMap Q
  let A := L - U.comp down
  have inv : A.IsInvertible := e.invertible f (fun x =>
    ⟨(p _).trans (congrArg (massShift i) (down_one 18 x)),
      (q _).trans (congrArg (massShift o) (down_two 18 x))⟩)
  let D := 1 + ‖U‖
  let C := 1 + ‖L‖ + ‖A.inverse‖ * D
  have hd : 1 ≤ D := le_add_of_nonneg_right (norm_nonneg _)
  have hc : 0 < C := by unfold C D; positivity
  refine ⟨C,hc,?_⟩
  intro x
  have A₁ : ‖A x‖ ≤ D * (‖L x‖ + ‖down x‖) := by
    refine (norm_sub_le (L x) (U (down x))).trans ?_
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) hd)
      ((U.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left one_pos.le)
        (norm_nonneg _)))
  refine ⟨(L.le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)),?_⟩
  · exact (le_add_of_nonneg_left one_pos.le).trans
      (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (one_pos.le.trans hd)))
  calc
    ‖x‖ = ‖A.inverse (A x)‖ := by rw [inv.inverse_apply_self]
    _ ≤ ‖A.inverse‖ * ‖A x‖ := A.inverse.le_opNorm _
    _ ≤ ‖A.inverse‖ * (D * (‖L x‖ + ‖down x‖)) :=
      mul_le_mul_of_nonneg_left A₁ (norm_nonneg _)
    _ ≤ C * (‖L x‖ + ‖down x‖) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end Region

end ShapeAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

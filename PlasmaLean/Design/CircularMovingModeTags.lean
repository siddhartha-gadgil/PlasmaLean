/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPolynomialCoercivity

/-! # Multiplicity and norms for real trial coordinates on two surfaces -/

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

open CurvedFace

open CoilControl.SmoothBoundary

open scoped ContDiff


open Frequency CoilControl PhaseData


namespace Frequency

abbrev TwoFaces (S : Finset FaceMode) := Bool × ↥S

def tag (S : Finset FaceMode) (j : TwoFaces S) := fold j.2.val

private theorem sign_inj {x y : ℤ} (eq : |x| = |y|)
    (s : decide (0 ≤ x) = decide (0 ≤ y)) : x = y := by
  by_cases hx : 0 ≤ x
  · have hy : 0 ≤ y := of_decide_eq_true (s.symm.trans (decide_eq_true hx))
    simpa [abs_of_nonneg hx,abs_of_nonneg hy] using eq
  have hy : ¬ 0 ≤ y := of_decide_eq_false (s.symm.trans (decide_eq_false hx))
  simpa only [abs_of_neg (lt_of_not_ge hx),abs_of_neg (lt_of_not_ge hy),neg_inj] using eq

theorem tag_mult (S : Finset FaceMode) : Multiplicity 8 (tag S) := by
  intro p
  let signs := fun j : TwoFaces S =>
    (j.1,decide (0 ≤ j.2.val.1),decide (0 ≤ j.2.val.2))
  have size : (Finset.univ : Finset (Bool × Bool × Bool)).card = 8 := by simp
  rw [← size]
  apply Finset.card_le_card_of_injOn signs (fun _ _ => Finset.mem_univ _)
  intro x hx y hy e
  have same := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  simp only [signs,Prod.mk.injEq] at e
  simp only [tag,fold,Prod.mk.injEq] at same
  exact Prod.ext e.1 (Subtype.ext (Prod.ext (sign_inj same.1 e.2.1) (sign_inj same.2 e.2.2)))

def onFace {S : Finset FaceMode} (z : TwoFaces S → ℝ) (b : Bool) (k : FaceMode) :=
  if h : k ∈ S then z (b,⟨k,h⟩) else 0

theorem sum_faces {S : Finset FaceMode} (z : TwoFaces S → ℝ) (f : FaceMode → ℝ → ℝ) :
    (∑ j, f j.2.val (z j)) =
      (∑ k ∈ S, f k (onFace z false k)) + (∑ k ∈ S, f k (onFace z true k)) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,add_comm,← Finset.sum_attach S,
    ← Finset.sum_attach S]
  simp [onFace]

end Frequency
end PlasmaLean.Circular.Construction.Flow.Persist

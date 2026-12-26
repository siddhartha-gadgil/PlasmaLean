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

/-- A signed frequency and a choice of surface. -/
abbrev TwoFaces (S : Finset FaceMode) := Bool × ↥S

/-- Fold signs to compare the decay of real basis elements. -/
def tag (S : Finset FaceMode) (j : TwoFaces S) := fold j.2.val

private def side (x : ℤ) : Bool := if 0 ≤ x then true else false

private theorem sign_inj {x y : ℤ} (eq : |x| = |y|)
    (s : side x = side y) : x = y := by
  unfold side at s
  split_ifs at s with hx hy hy
  · simpa [abs_of_nonneg hx,abs_of_nonneg hy] using eq
  · simpa only [abs_of_neg (lt_of_not_ge hx),abs_of_neg (lt_of_not_ge hy),neg_inj] using eq

/-- At most four choices of signs and two surfaces share a folded frequency. -/
theorem tag_mult (S : Finset FaceMode) : Multiplicity 8 (tag S) := by
  intro p
  let signs := fun j : TwoFaces S =>
    (j.1,side j.2.val.1,side j.2.val.2)
  have size : (Finset.univ : Finset (Bool × Bool × Bool)).card = 8 := by simp
  rw [← size]
  apply Finset.card_le_card_of_injOn signs (fun _ _ => Finset.mem_univ _)
  intro x hx y hy e
  have same := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  simp only [signs,Prod.mk.injEq] at e
  simp only [tag,fold,Prod.mk.injEq] at same
  exact Prod.ext e.1 (Subtype.ext (Prod.ext (sign_inj same.1 e.2.1) (sign_inj same.2 e.2.2)))

/-- Extend one surface's finite coordinate vector by zero. -/
def onFace {S : Finset FaceMode} (z : TwoFaces S → ℝ) (b : Bool) (k : FaceMode) :=
  if h : k ∈ S then z (b,⟨k,h⟩) else 0

/-- Split a sum on the product into the two surface sums. -/
theorem sum_faces {S : Finset FaceMode} (z : TwoFaces S → ℝ) (f : FaceMode → ℝ → ℝ) :
    (∑ j, f j.2.val (z j)) =
      (∑ k ∈ S, f k (onFace z false k)) + (∑ k ∈ S, f k (onFace z true k)) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,add_comm,← Finset.sum_attach S,
    ← Finset.sum_attach S]
  simp [onFace]

end Frequency
end PlasmaLean.Circular.Construction.Flow.Persist

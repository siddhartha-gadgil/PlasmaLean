/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTurn

/-! # Folded decay from real translation orbits -/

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


/-- A bound on the four entries of a translated two-by-two block. -/
structure TurnBound (n : ℕ) (p q a b c d M : ℝ) : Prop where
  aa : |iteratedDeriv n (turn p q a b c d) 0| ≤ M
  ab : |iteratedDeriv n (turn p (-q) b a d c) 0| ≤ M
  ba : |iteratedDeriv n (turn (-p) q c d a b) 0| ≤ M
  bb : |iteratedDeriv n (turn (-p) (-q) d c b a) 0| ≤ M

variable {n : ℕ} {p q a b c d M : ℝ}

theorem TurnBound.flip (h : TurnBound n p q a b c d M) :
    TurnBound n p (-q) a (-b) c (-d) M := by
  have e (u v w x y z : ℝ) : turn u (-v) w (-x) y (-z) = turn u v w x y z := by
    funext t
    simp [turn]
  have f (u v w x y z : ℝ) : turn u v (-w) x (-y) z = -turn u (-v) w x y z := by
    funext t
    simp [turn]
    ring
  constructor
  · rw [e]; exact h.aa
  · rw [neg_neg,f,iteratedDeriv_neg,abs_neg]; exact h.ab
  · rw [e]; exact h.ba
  · rw [neg_neg,f,iteratedDeriv_neg,abs_neg]; exact h.bb

theorem TurnBound.deriv (h : TurnBound n p q a b c d M) :
    ‖iteratedDeriv n (translate (p-q) (character a b c d)) 0‖ ≤ 4*M :=
  turn_deriv h.aa h.ab h.ba h.bb

/-- Half-order norm weight on an entry of the energy form. -/
def pairWeight (k l : FaceMode) := Real.sqrt (R k 0) * Real.sqrt (R l 0)

theorem pairWeight_neg (k l : FaceMode) : pairWeight k (-l) = pairWeight k l := by
  simp [pairWeight,R]

private theorem phase_bound (n : ℕ) (k l : FaceMode) {B : ℝ} (pb : 0 ≤ B)
    (base : ‖character a b c d‖ ≤ 4 * (B * pairWeight k l))
    (x : TurnBound (n+1) k.1 l.1 a b c d (B * pairWeight k l))
    (y : TurnBound (n+1) k.2 l.2 a b c d (B * pairWeight k l)) :
    |(character a b c d).re| * R (fold k) (fold l) ^ n ≤
      (3^(n+1) * (2*(4*B))) * min (R k 0) (R l 0) := by
  have r := one_le (fold k) (fold l)
  apply (mul_le_mul (Complex.abs_re_le_norm _) (pow_le_pow_left₀
    (zero_le_one.trans r) (fold_le k l) n) (by positivity) (norm_nonneg _)).trans
  apply half_decay n k l _ (by positivity : 0 ≤ 4*B)
  · rw [mul_assoc]; exact base
  · rw [mul_assoc]; exact x.deriv
  · rw [mul_assoc]; exact y.deriv

/-- Derivative bounds on real rotations imply the required matrix decay. -/
theorem orbit_decay (n : ℕ) (k l : FaceMode) {B : ℝ} (pb : 0 ≤ B)
    (ha : |a| ≤ B * pairWeight k l) (hb : |b| ≤ B * pairWeight k l)
    (hc : |c| ≤ B * pairWeight k l) (hd : |d| ≤ B * pairWeight k l)
    (x : TurnBound (n+1) k.1 l.1 a b c d (B * pairWeight k l))
    (y : TurnBound (n+1) k.2 l.2 a b c d (B * pairWeight k l)) :
    |a| * R (fold k) (fold l) ^ n ≤
      (3^(n+1) * (2*(4*B))) * min (R k 0) (R l 0) := by
  have u := phase_bound n k l pb (char_bound ha hb hc hd) x y
  have v := phase_bound n k (-l) (a := a) (b := -b) (c := c) (d := -d) pb
    (by rw [pairWeight_neg]; exact char_bound ha (by rwa [abs_neg]) hc (by rwa [abs_neg]))
    (by simpa only [Prod.fst_neg,Int.cast_neg,pairWeight_neg] using x.flip)
    (by simpa only [Prod.snd_neg,Int.cast_neg,pairWeight_neg] using y.flip)
  have f : fold (-l) = fold l := by simp [fold]
  rw [f, ← fold_zero (-l),f,fold_zero] at v
  have r := one_le (fold k) (fold l)
  have w := abs_add_le (character a b c d).re (character a (-b) c (-d)).re
  rw [character_recombine,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at w
  linarith only [u,v,mul_le_mul_of_nonneg_right w
    (pow_nonneg (zero_le_one.trans r) n)]

end Frequency
end Persist
end PlasmaLean.Circular.Construction.Flow

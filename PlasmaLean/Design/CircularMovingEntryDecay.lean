/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitDecay

/-! # An angular derivative criterion for the pressure matrix -/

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


/-- The orbit of one entry under simultaneous translation of its arguments. -/
def orbitEntry (A : FaceMode → FaceMode → ℝ) (w : FaceMode → ℤ) (k l : FaceMode) :=
  turn (w k) (w l) (A k l) (A k (-l)) (A (-k) l) (A (-k) (-l))

/-- Bounds for derivatives in one of the angular coordinates. -/
def OrbitBound (A : FaceMode → FaceMode → ℝ) (w : FaceMode → ℤ) (n : ℕ) (M : ℝ) :=
  ∀ k l, |iteratedDeriv n (orbitEntry A w k l) 0| ≤ M * pairWeight k l

theorem pairWeight_neg_left (k l : FaceMode) : pairWeight (-k) l = pairWeight k l := by
  simp [pairWeight,R]

theorem OrbitBound.block {A : FaceMode → FaceMode → ℝ} {w : FaceMode → ℤ} {n : ℕ}
    {M B : ℝ} (bd : OrbitBound A w n M) (neg : ∀ k, w (-k) = -w k)
    (le : M ≤ B) (k l : FaceMode) :
    TurnBound n (w k) (w l) (A k l) (A k (-l)) (A (-k) l) (A (-k) (-l))
      (B * pairWeight k l) := by
  have v (x y) := (bd x y).trans (mul_le_mul_of_nonneg_right le
    (show 0 ≤ pairWeight x y by unfold pairWeight; positivity))
  constructor
  · exact v k l
  · simpa only [orbitEntry,neg,Int.cast_neg,neg_neg,pairWeight_neg] using v k (-l)
  · simpa only [orbitEntry,neg,Int.cast_neg,neg_neg,pairWeight_neg_left] using v (-k) l
  · simpa only [orbitEntry,neg,Int.cast_neg,neg_neg,pairWeight_neg_left,pairWeight_neg]
      using v (-k) (-l)

/-- Interaction of two physical modes, with independent choices of surface. -/
def entry {i o : CurvedFace} {s : ℕ}
    (shape : ∀ x : SurfacePair, ShapeDerivative i o (synthesis s x.1) (synthesis s x.2))
    (b c : Bool) (k l : FaceMode) :=
  totalEnergy (shape (atom s b k)) (shape (atom s c l))

theorem entry_decay (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    {s : ℕ} (hs : 4 ≤ s)
    (shape : ∀ x : SurfacePair, ShapeDerivative i o (synthesis s x.1) (synthesis s x.2))
    (n : ℕ) {M : ℝ}
    (dx : ∀ b c, OrbitBound (entry shape b c) Prod.fst (n+1) M)
    (dy : ∀ b c, OrbitBound (entry shape b c) Prod.snd (n+1) M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b c k l,
      |entry shape b c k l| * R (fold k) (fold l) ^ n ≤ C * min (R k 0) (R l 0) := by
  obtain ⟨D,pD,bd⟩ := atom_mixed i o oi oo axis ci co nest hs shape
  let B := max D M
  have pb : 0 ≤ B := pD.le.trans (le_max_left _ _)
  refine ⟨3^(n+1) * (2*(4*B)),by positivity,?_⟩
  intro b c k l
  have h (x y : FaceMode) : |entry shape b c x y| ≤ B * pairWeight x y :=
    (bd b c x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine orbit_decay n k l pb (h k l) ?_ ?_ ?_
    ((dx b c).block (fun _ => rfl) (le_max_right _ _) k l)
    ((dy b c).block (fun _ => rfl) (le_max_right _ _) k l)
  · simpa only [pairWeight_neg] using h k (-l)
  · simpa only [pairWeight_neg_left] using h (-k) l
  · simpa only [pairWeight_neg_left,pairWeight_neg] using h (-k) (-l)

end Frequency
end Persist
end PlasmaLean.Circular.Construction.Flow

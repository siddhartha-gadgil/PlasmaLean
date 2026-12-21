/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs

/-! # Two Hamilton–Jacobi graphs with inverse straightening coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

/-- Data on a lifted torus. A is the inverse angular label. The
Hamiltonian can depend on both coordinates of the base point. -/
structure TiltGraph (H V : ℝ × ℝ → ℝ → ℝ) (l L ω b : ℝ) where
  F : ℝ × ℝ → ℝ
  A : ℝ × ℝ → ℝ
  c : ℝ
  cf : ContDiff ℝ 1 F
  ca : ContDiff ℝ 1 A
  fa : ∀ x y, F (x+2*π,y) = F (x,y)+2*π*b
  fu : ∀ x y, F (x,y+2*π) = F (x,y)+2*π*c
  pa : ∀ x y, A (x+2*π,y) = A (x,y)+2*π
  pu : ∀ x y, A (x,y+2*π) = A (x,y)
  bound : ∀ z, fderiv ℝ A z (1,0) ∈ Icc l L
  hj : ∀ z, fderiv ℝ F z (0,1) = -H z (fderiv ℝ F z (1,0))
  flow : ∀ z, fderiv ℝ A z (0,1) + V z (fderiv ℝ F z (1,0))*fderiv ℝ A z (1,0) = ω

namespace TiltGraph
variable {H V : ℝ × ℝ → ℝ → ℝ} {l L ω η b e : ℝ}
    (X : TiltGraph H V l L ω b) (Y : TiltGraph H V l L η e)

def mom (z : ℝ × ℝ) := fderiv ℝ X.F z (1,0)
def jac (z : ℝ × ℝ) := fderiv ℝ X.A z (1,0)

structure Curvature (m M : ℝ) : Prop where
  diff : ∀ z, ∀ p ∈ uIcc (X.mom z) (Y.mom z), HasDerivAt (H z) (V z p) p
  curv : ∀ z, ∀ p ∈ uIcc (X.mom z) (Y.mom z),
    ∃ d, HasDerivAt (V z) d p ∧ m ≤ d ∧ d ≤ M

theorem Curvature.flip {m M : ℝ} (d : Curvature X Y m M) : Curvature Y X m M := by
  constructor
  · intro z
    rw [uIcc_comm]
    exact d.diff z
  · intro z
    rw [uIcc_comm]
    exact d.curv z

end TiltGraph

end PlasmaLean.Circular.CoilControl

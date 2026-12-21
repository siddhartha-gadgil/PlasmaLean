/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularNewtonBudget
public import PlasmaLean.Design.CircularNewtonGraph
public import PlasmaLean.Design.CircularNewtonInverse

/-! # Approximate graphs and their common momentum domain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

abbrev Phase := (ℝ × ℝ) × ℝ
abbrev Ham := ℝ × ℝ → ℝ → ℝ

structure Domain (H V : Ham) (m M : ℝ) where
  S : Set Phase
  closed : IsClosed S
  energy : ContinuousOn (Function.uncurry H) S
  velocity : ContinuousOn (Function.uncurry V) S
  segment : ∀ z x y, (z,x) ∈ S → (z,y) ∈ S → ∀ u ∈ uIcc x y, (z,u) ∈ S
  diff : ∀ z x, (z,x) ∈ S → HasDerivAt (H z) (V z x) x
  curv : ∀ z x, (z,x) ∈ S → ∃ d, HasDerivAt (V z) d x ∧ m ≤ d ∧ d ≤ M

def state (X W : Label) (z : ℝ × ℝ) : Phase :=
  ((X z,z.2),fderiv ℝ W z (1,0) / fderiv ℝ X z (1,0))

def energyError (H : Ham) (X W : Label) (z : ℝ × ℝ) :=
  fderiv ℝ W z (0,1) - (state X W z).2 * fderiv ℝ X z (0,1) +
    Function.uncurry H (state X W z)

def flowError (V : Ham) (ω : ℝ) (X W : Label) (z : ℝ × ℝ) :=
  Function.uncurry V (state X W z) -
    (fderiv ℝ X z (0,1) + ω * fderiv ℝ X z (1,0))

structure Orbit (d : Budget) {H V : Ham} {m M : ℝ} (U : Domain H V m M)
    (ω : ℝ) (b : ℕ → ℝ) where
  X : ℕ → Label
  W : ℕ → Label
  c : ℕ → ℝ
  init : X 0 = Prod.fst
  cx : d.Corrections X
  cw : d.Corrections W
  xa : ∀ n x y, X n (x+2*π,y) = X n (x,y)+2*π
  xu : ∀ n x y, X n (x,y+2*π) = X n (x,y)
  wa : ∀ n x y, W n (x+2*π,y) = W n (x,y)+2*π*b n
  wu : ∀ n x y, W n (x,y+2*π) = W n (x,y)+2*π*c n
  inside : ∀ n z, state (X n) (W n) z ∈ U.S
  E : ∀ n z, |energyError H (X n) (W n) z| ≤ d.e n
  R : ∀ n z, |flowError V ω (X n) (W n) z| ≤ d.e n

end PlasmaLean.Circular.CoilControl.Newton

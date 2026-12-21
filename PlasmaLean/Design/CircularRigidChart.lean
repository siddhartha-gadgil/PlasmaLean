/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRigidComparison

/-! # Nonvanishing twist separates the two actions by Rolle's theorem -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

structure TwistChart (P : Plane → Plane) (Ω : ℝ) where
  C : Plane → Plane
  R : Plane → Plane
  lo : ℝ
  hi : ℝ
  cont : ContinuousOn R (univ ×ˢ Icc lo hi)
  action : ∀ x I, I ∈ Icc lo hi → P (C (x,I)) = C (R (x,I))
  angle : ∀ x I y J, I ∈ Icc lo hi → J ∈ Icc lo hi →
    C (R (x,I)) = C (y,J) → ∃ k : ℤ, (R (x,I)).1 = y + k • (2*π)
  near : ∀ x I, I ∈ Icc lo hi → |(R (x,I)).1 - x - Ω| < 2*π
  twist : ∀ x I, I ∈ Ioo lo hi → deriv (fun t => (R (x,t)).1) I ≠ 0

namespace TwistChart
variable {P : Plane → Plane} {Ω : ℝ} (d : TwistChart P Ω)

theorem separate (x : ℝ) {a b : ℝ} (ha : a ∈ Icc d.lo d.hi) (hb : b ∈ Icc d.lo d.hi)
    (eq : (d.R (x,a)).1 = (d.R (x,b)).1) : a = b := by
  have aux (u v : ℝ) (hu : d.lo ≤ u) (hv : v ≤ d.hi) (lt : u < v)
      (same : (d.R (x,u)).1 = (d.R (x,v)).1) : False := by
    have cont : ContinuousOn (fun t => (d.R (x,t)).1) (Icc u v) :=
      (d.cont.fst).comp (f := fun t => (x,t)) (by fun_prop)
        (fun _ ht => ⟨trivial,Icc_subset_Icc hu hv ht⟩)
    obtain ⟨t,ht,zero⟩ := exists_deriv_eq_zero lt cont same
    exact d.twist x t ⟨hu.trans_lt ht.1,ht.2.trans_le hv⟩ zero
  rcases lt_trichotomy a b with lt|e|lt
  · exact (aux a b ha.1 hb.2 lt eq).elim
  · exact e
  · exact (aux b a hb.1 ha.2 lt eq.symm).elim

structure Lift (d : TwistChart P Ω) (Z : ℝ → Plane) where
  X : ℝ → ℝ
  I : ℝ → ℝ
  cx : Continuous X
  ci : Continuous I
  degree : ∀ t, X (t+2*π) = X t + 2*π
  inside : ∀ t, I t ∈ Icc d.lo d.hi
  chart : ∀ t, Z t = d.C (X t,I t)

end TwistChart

end PlasmaLean.Circular.Construction.Flow

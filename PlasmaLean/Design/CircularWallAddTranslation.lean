/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCanonicalStep

/-! # Constant real translation of a canonical return -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries


theorem CanonicalData.add_translation {P : Angles → Angles} {X : ℂ → Angles}
    {Ω b M ε e J R E : ℝ} {a : Angles}
    (h : CanonicalData P X Ω b M ε e J R) (ra : RealPair a)
    (bd : ∀ z : ℂ, |z.im| < b → ‖residual (fun x => P x + a) X Ω z‖ ≤ E) :
    CanonicalData (fun x => P x + a) X Ω b M ε E J R := by
  have d : fderiv ℂ (fun x => P x + a) = fderiv ℂ P := by
    funext x
    rw [fderiv_add_const]
  have j : jac (fun x => P x + a) X = jac P X := by
    funext z
    unfold jac
    rw [d]
  refine ⟨⟨h.one,h.hol,fun z hz => (h.ret z hz).add_const a,h.regular,h.nonzero,
    h.tangent,h.density,h.angleInv,h.densityInv,?_,?_,?_⟩,
    ⟨h.periods.curve,?_,h.periods.density⟩,⟨h.real.curve,h.real.tangent,?_,h.real.density,?_⟩,
    h.two,h.pj,h.pr,h.slope,?_,?_,bd⟩
  · rw [j]
    exact h.derivative
  · rw [j]
    exact h.transport
  · intro z _
    rw [sub_self,norm_zero]
    exact mul_nonneg (zero_le_one.trans h.one) (norm_nonneg _)
  · intro x
    rw [h.periods.ret,add_right_comm]
  · intro t
    simp [RealPair,(h.real.ret t).1,(h.real.ret t).2,ra.1,ra.2]
  · rw [j]
    exact h.real.vertical
  · intro z hz y hy
    obtain ⟨dy,ddy,by'⟩ := h.tube z hz y hy
    rw [d]
    exact ⟨dy.add_const a,ddy,by'⟩
  · intro z hz
    simpa only [torsion,j] using h.shear z hz

end RotationSeries

end PlasmaLean.Circular.Construction.Flow

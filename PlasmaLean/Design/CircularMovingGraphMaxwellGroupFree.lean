/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupMultiplier

/-! # The Fourier Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

def fourier : State ≃ₗᵢ[ℂ] State := Lp.fourierTransformₗᵢ Space Fiber

def free (t : ℝ) : State →ₗᵢ[ℂ] State :=
  fourier.symm.toLinearIsometry.comp ((multiplier t).comp fourier.toLinearIsometry)

theorem free_spec (u : State) (t : ℝ) : fourier (free t u) = act t (fourier u) :=
  fourier.apply_symm_apply _

theorem free_cont (u : State) : Continuous fun t => free t u :=
  fourier.symm.continuous.comp (act_cont (fourier u))

theorem free_zero (u : State) : free 0 u = u :=
  fourier.injective (by rw [free_spec,act_zero])

theorem group (s t : ℝ) (u : State) : free (s+t) u = free s (free t u) :=
  fourier.injective (by rw [free_spec,free_spec,free_spec,act_add])

def unitary (t : ℝ) : State ≃ₗᵢ[ℂ] State where
  toLinearEquiv := { (free t).toLinearMap with
    invFun := free (-t)
    left_inv := fun x => by change free (-t) (free t x) = x;rw [← group,neg_add_cancel,free_zero]
    right_inv := fun x => by change free t (free (-t) x) = x;rw [← group,add_neg_cancel,free_zero] }
  norm_map' := (free t).norm_map

theorem pairing (t : ℝ) (u v : State) :
    inner ℂ (free t u) v = inner ℂ u (free (-t) v) := by
  have a := (free t).inner_map_map u (free (-t) v)
  rw [← group,add_neg_cancel,free_zero] at a
  exact a

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup

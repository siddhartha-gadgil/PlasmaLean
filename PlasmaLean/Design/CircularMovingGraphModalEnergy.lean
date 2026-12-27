/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphModalFixed
public import PlasmaLean.Design.CircularMovingGraphKilledMoment
public import PlasmaLean.Theory.Fields.WeakQuasisymmetry
public import PlasmaLean.Design.CircularMovingGraphWaveConservation
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Energy along a Lorentz flight under a common modal potential -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open Set MeasureTheory Fields
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def kinetic (m : ℝ) (v : Space) := m/2 * ‖v‖^2

/-- The electric field is minus the gradient of the static scalar potential
paired with the modal coordinates z. The magnetic term does no work. -/
structure Driven (B : Space → Space) (ψ : Space → V) (z : V)
    (m q : ℝ) (p v : ℝ → Space) (h : ℝ) : Prop where
  mass : 0 < m
  position : ∀ t ∈ Icc 0 h, HasDerivAt p (v t) t
  velocity : ∀ t ∈ Icc 0 h, HasDerivAt v ((q/m) •
    (cross (v t) (B (p t)) - (fderiv ℝ ψ (p t)).adjoint z)) t

variable {B : Space → Space} {ψ : Space → V} {z : V}
  {m q h : ℝ} {p v : ℝ → Space}

theorem Driven.energy (d : Driven B ψ z m q p v h) (s : Differentiable ℝ ψ)
    (t : ℝ) (ht : t ∈ Icc 0 h) :
    kinetic m (v t) - kinetic m (v 0) = ⟪z,q • ψ (p 0) - q • ψ (p t)⟫ := by
  let E (r : ℝ) := kinetic m (v r) + q * ⟪z,ψ (p r)⟫
  have e (r : ℝ) (hr : r ∈ uIcc 0 t) : HasDerivAt E 0 r := by
    rw [uIcc_of_le ht.1] at hr
    have k := Icc_subset_Icc_right ht.2 hr
    have a := ((d.velocity r k).norm_sq).const_mul (m/2)
    have b := (s (p r)).hasFDerivAt.comp_hasDerivAt r (d.position r k)
    have f := ((innerSL ℝ z).hasFDerivAt.comp_hasDerivAt r b).const_mul q
    convert a.add f using 1
    · rfl
    rw [innerSL_apply_apply,real_inner_smul_right,inner_sub_right,inner_cross_left_self,
      real_inner_comm _ (v r),ContinuousLinearMap.adjoint_inner_left]
    have pm := d.mass
    field_simp
    ring
  have g := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := E) (f' := fun _ => 0)
    e intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at g
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right]
  unfold E at g
  linarith

end PlasmaLean.Circular.Construction.Flow.Persist.Bath

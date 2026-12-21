/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGraphShear

/-! # The two columns of the derivative in the invariant graph frame -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace InvariantGraph

variable {τ s r : ℝ} {E : Plane → Plane} (g : InvariantGraph τ s r E)

def linear (t : ℝ) := fderiv ℝ (twistStep τ s E) (g.X t)

def normal (ρ : ℝ → ℝ) (t : ℝ) : Plane := (ρ t * deriv g.H t)⁻¹ • ((0,1) : Plane)

theorem differentiable_step (h : CircleInput τ s r E) (t : ℝ) :
    DifferentiableAt ℝ (twistStep τ s E) (g.X t) := by
  have a := (h.2.2.2.2.2.1 _ ⟨trivial,g.interior h.2.2.1 t⟩).differentiableAt
  unfold twistStep
  fun_prop

theorem tangent (h : CircleInput τ s r E) (t : ℝ) :
    g.linear t (deriv g.X t) = deriv g.X (t+shift τ s r) := by
  have dx (u : ℝ) := (g.smooth.differentiable (by norm_num) u).hasDerivAt
  have d := (g.differentiable_step h t).hasFDerivAt.comp_hasDerivAt t (dx t)
  have eq : twistStep τ s E ∘ g.X = fun u => g.X (u+shift τ s r) := funext g.equation
  rw [eq] at d
  have e := (dx (t+shift τ s r)).scomp t ((hasDerivAt_id' t).add_const (shift τ s r))
  simpa [linear] using d.unique e

theorem tangent_fst (t : ℝ) : (deriv g.X t).1 = deriv g.H t :=
  by
    have e : HasDerivAt (fun u => g.H u) (deriv g.X t).1 t :=
      (g.smooth.differentiable (by norm_num) t).hasDerivAt.fst
    exact e.deriv.symm

theorem vertical (h : CircleInput τ s r E) (t : ℝ) :
    deriv (fun u => (twistStep τ s E ((g.X t).1,u)).1) (g.X t).2 =
      (g.linear t (0,1)).1 := by
  have line : HasDerivAt (fun u : ℝ => ((g.X t).1,u)) ((0,1) : Plane) (g.X t).2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have e : HasDerivAt (fun u => (twistStep τ s E ((g.X t).1,u)).1)
      (g.linear t (0,1)).1 (g.X t).2 :=
    ((g.differentiable_step h t).hasFDerivAt.comp_hasDerivAt
      (f := fun u => ((g.X t).1,u)) (g.X t).2 line).fst
  exact e.deriv

def area (a b : Plane) := a.1*b.2 - a.2*b.1

theorem frame (h : CircleInput τ s r E) (ρ : ℝ → ℝ) (pos : ∀ t, 0 < ρ t)
    (preserve : ∀ t a b, ρ (t+shift τ s r) * area (g.linear t a) (g.linear t b) =
      ρ t * area a b) (t : ℝ) :
    g.linear t (g.normal ρ t) =
      g.shear ρ t • deriv g.X (t+shift τ s r) + g.normal ρ (t+shift τ s r) := by
  have nz (u : ℝ) : deriv g.H u ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (g.slope u).1)
  have np (u : ℝ) := (pos u).ne'
  have det := preserve t (deriv g.X t) (0,1)
  rw [g.tangent h] at det
  simp only [area,tangent_fst,mul_one,mul_zero,sub_zero] at det
  rw [normal,map_smul,shear,g.vertical h,normal]
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul,
    tangent_fst,mul_zero,add_zero,mul_one]
  · field_simp [np,nz]
  · field_simp [np,nz]
    linarith

end InvariantGraph

end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallDamp
public import PlasmaLean.Design.CircularWallParseval
public import PlasmaLean.Design.CircularWallWave

/-! # Spatial derivatives of finite cylinder extensions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

def extensionPoly (S : Finset FaceMode) (a : FaceMode → ℂ) (r : ℝ) :=
  facePoly S (damp a r)

theorem extension_zero (S : Finset FaceMode) (a : FaceMode → ℂ) :
    extensionPoly S a 0 = facePoly S a := by
  have eq : damp a 0 = a := by ext k; simp [damp]
  rw [extensionPoly,eq]

theorem extension_radial (S : Finset FaceMode) (a : FaceMode → ℂ) (r : ℝ) :
    (fun z => deriv (fun s => extensionPoly S a s z) r) =
    facePoly S (fun k => -(halfWeight k:ℂ) * damp a r k) := by
  funext z
  exact (HasDerivAt.fun_sum (fun k (_ : k ∈ S) =>
    (damp_deriv a r k).mul_const (faceWave k z))).deriv

def faceDx (F : Plane → ℂ) (u z : Plane) := fderiv ℝ F z u

theorem face_dx (S : Finset FaceMode) (a : FaceMode → ℂ) (u : Plane) :
    faceDx (facePoly S a) u =
    facePoly S (fun k => Complex.I * ((k.1:ℂ)*u.1 + (k.2:ℂ)*u.2) * a k) := by
  funext z
  unfold faceDx facePoly
  rw [fderiv_fun_sum (fun k _ => (faceWave_diff k z).const_mul (a k))]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [fderiv_const_mul (faceWave_diff k z),smul_apply,
    smul_eq_mul,faceWave_deriv]
  ring

end Persist

end PlasmaLean.Circular.Construction.Flow

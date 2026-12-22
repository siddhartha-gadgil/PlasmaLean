/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFirstCost
public import PlasmaLean.Design.CircularWallPairing

/-! # Joint volume and boundary pairing in collar coordinates -/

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

structure CollarPair where
  bulk : ℝ → Plane → ℂ
  far : Plane → ℂ
  cb : Continuous (Function.uncurry bulk)
  cf : Continuous far

def CollarPair.control (q : CollarPair) (h B D : ℝ) :=
  (∫ r in (0:ℝ)..h, faceCost (q.bulk r)) ≤ B ∧ faceCost q.far ≤ D

def CollarPair.apply (q : CollarPair) (h : ℝ) (G : ℝ → Plane → ℂ) :=
  (∫ r in (0:ℝ)..h, faceMean (q.bulk r * G r)) + faceMean (q.far * G h)

theorem pair_add {x y : ℂ} : ‖x+y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans
  nlinarith [sq_nonneg (‖x‖-‖y‖)]

theorem CollarPair.bound {q : CollarPair} {h B D I J : ℝ} {G : ℝ → Plane → ℂ}
    (ph : 0 ≤ h) (pb : 0 ≤ B) (pd : 0 ≤ D) (control : q.control h B D)
    (cg : Continuous (Function.uncurry G))
    (i : (∫ r in (0:ℝ)..h, faceCost (G r)) ≤ I) (j : faceCost (G h) ≤ J) :
    ‖q.apply h G‖^2 ≤ 2*(B*I+D*J) := by
  have cont (t : ℝ) : Continuous (G t) := cg.comp
    (continuous_const.prodMk continuous_id : Continuous (fun z : Plane => (t,z)))
  have nn : 0 ≤ ∫ r in (0:ℝ)..h, faceCost (G r) :=
    intervalIntegral.integral_nonneg ph (fun r _ => faceCost_nonneg (cont r))
  refine pair_add.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
  · exact (bulk_pair (A := q.bulk) (B := G) q.cb cg ph).trans (mul_le_mul control.1 i nn pb)
  · exact (face_cauchy q.cf (cont h)).trans
      (mul_le_mul control.2 j (faceCost_nonneg (cont h)) pd)

theorem CollarPair.mean {q : CollarPair} {h B D : ℝ}
    (ph : 0 ≤ h) (pb : 0 ≤ B) (pd : 0 ≤ D) (control : q.control h B D) :
    ‖q.apply h (fun _ _ => 1)‖^2 ≤ 2*(B*h+D) := by
  have one : faceCost (fun _ => 1) = 1 := by
    rw [faceCost_real]
    simp
    field_simp
  simpa only [mul_one] using q.bound (G := fun _ _ => 1) (I := h) (J := 1) ph pb pd control
    continuous_const (by simp [one]) one.le

end Persist

end PlasmaLean.Circular.Construction.Flow

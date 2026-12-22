/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTubeData

/-! # Uniform analytic estimates for curves in the canonical tube -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

open Persist Metric

variable {P : Angles → Angles} {F : Plane → Plane} {α w N J R : ℝ}
  {X : ℂ → Angles} {Ω b ε r D E : ℝ} {v : Angles}

theorem CanonicalTube.trial (h : CanonicalTube P F α w N J R)
    (pb : 0 < b) (le : b ≤ w) (sm : ε ≤ 1/4) (cap : D ≤ ε) (fit : D+|r| ≤ R)
    (x : WallTrial P (flatLaunch r) X v Ω b D E) :
    CanonicalData P X Ω b (N^4) ε (E+‖v‖) J R := by
  have hn := h.pn
  have pn : 1 ≤ N := by linarith
  have pr := h.pr
  have near (z : ℂ) (hz : |z.im| < b) : dist (X z) ((z,0):Angles) ≤ R := by
    have m : dist (flatLaunch r z) ((z,0):Angles) = |r| := by
      simp [flatLaunch,Prod.dist_eq]
    refine (dist_triangle _ (flatLaunch r z) _).trans ?_
    rw [m,dist_eq_norm]
    exact (add_le_add (x.near z hz) le_rfl).trans fit
  have tube (z : ℂ) (hz : |z.im| < b) (y : Angles) (hy : y ∈ closedBall (X z) R) :=
    h.tube z (hz.trans_le le) y (mem_closedBall.mpr
      ((dist_triangle _ (X z) _).trans (by linarith [near z hz,mem_closedBall.mp hy])))
  have atX (z : ℂ) (hz : |z.im| < b) := tube z hz _ (mem_closedBall_self pr.le)
  have slope (z : ℂ) (hz : |z.im| < b) : ‖deriv X z - (1,0)‖ ≤ ε := by
    simpa only [flatLaunch_deriv] using (x.slope z hz).trans cap
  have lo (z : ℂ) (hz : |z.im| < b) : 1/2 ≤ ‖(deriv X z).1‖ := by
    have m : ‖(deriv X z).1-1‖ ≤ ε := (norm_fst_le _).trans (slope z hz)
    linarith [norm_sub_norm_le (1:ℂ) (deriv X z).1,norm_sub_rev ((deriv X z).1) 1,
      norm_one (α := ℂ)]
  have geo : Geometry P X (fun _ => 1) Ω b N := by
    refine ⟨pn,x.hol,fun z hz => (atX z hz).1,?_,fun _ _ => one_ne_zero,?_,
      fun _ _ => by simpa,?_,fun _ _ => by simpa,fun z hz => (atX z hz).2.2.2.1,?_,?_⟩
    · intro z hz
      exact norm_pos_iff.mp (by linarith [lo z hz])
    · intro z hz
      have m : ‖((1,0):Angles)‖ = 1 := by simp [Prod.norm_def]
      linarith [slope z hz,norm_sub_norm_le (deriv X z) ((1,0):Angles)]
    · intro z hz
      rw [norm_inv,inv_eq_one_div]
      exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
        (by norm_num) (lo z hz)).trans (by linarith)
    · intro z hz
      rw [mul_one]
      exact (atX z hz).2.2.1
    · intro z _
      rw [sub_self,norm_zero]
      exact mul_nonneg (by linarith) (norm_nonneg _)
  have big : N ≤ N^4 := le_self_pow₀ pn (by norm_num)
  have geom : Geometry P X (fun _ => 1) Ω b (N^4) :=
    ⟨pn.trans big,geo.hol,geo.ret,geo.regular,geo.nonzero,
      fun z hz => (geo.tangent z hz).trans big,fun z hz => (geo.density z hz).trans big,
      fun z hz => (geo.angleInv z hz).trans big,fun z hz => (geo.densityInv z hz).trans big,
      fun z hz => (geo.derivative z hz).trans big,geo.transport,fun z hz =>
        (geo.variation z hz).trans (mul_le_mul_of_nonneg_right big (norm_nonneg _))⟩
  have ht (t : ℝ) : |(t:ℂ).im| < b := by simpa using pb
  refine ⟨geom,x.periods,⟨x.real,fun t => real_tangent x.real t (x.hol _ (ht t)),
    fun t => h.real (x.real t),fun _ => by simp,fun t => h.vertical (x.real t) (geo.ret _ (ht t))⟩,
    hn.trans big,h.pj,h.pr,slope,?_,fun _ hz => geo.shear_bound hz,?_⟩
  · intro z hz y hy
    obtain ⟨a,c,_,_,j⟩ := tube z hz y hy
    exact ⟨a,c,j⟩
  · intro z hz
    have eq : residual P X Ω z = residual (fun a => P a+v) X Ω z-v := by
      simp only [residual]; abel
    rw [eq]
    exact (norm_sub_le _ _).trans (add_le_add (x.small z hz) le_rfl)

end RotationSeries

end PlasmaLean.Circular.Construction.Flow

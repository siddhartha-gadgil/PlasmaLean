/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallAccumulation

/-! # Canonical complex tubes from the real analytic return -/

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

theorem canonical_extension {F : Plane → Plane} {α r : ℝ} (pr : 0 < r)
    (af : AnalyticOnNhd ℝ F (band (fun _ => 0) r)) (df : degree F)
    (ar : Preserves (band (fun _ => 0) r) F (fun _ => 1))
    (eq : ∀ t, F (t,0) = (t+2*π*α,0)) :
    ∃ P w N J R, 0 < w ∧ CanonicalTube P F α w N J R := by
  obtain ⟨P,per,agree,an⟩ := hol_return df
  have ap := fun x hx => an x (af x hx)
  have ins (t : ℝ) : (t,0) ∈ band (fun _ => 0) r := by simpa [band] using pr
  let A := fun t : ℝ => ((t,0):Angles)
  have ae (t : ℝ) : A t = embedPoint (t,0) := by simp [embedPoint,A]
  have ca : Continuous A := by unfold A; fun_prop
  have pa (t) : A (t+2*π) = A t + ((2*π,0):Angles) := by simp [A,Prod.mk_add_mk]
  have ax (t : ℝ) : AnalyticAt ℂ P (A t) := by rw [ae]; exact ap _ (ins t)
  have loc (t : ℝ) : ∃ B : ℝ, ∀ᶠ z in 𝓝 (A t), RotationSeries.Patch P (fun _ => 1) z B := by
    rw [ae]
    apply RotationSeries.local_patch (ap _ (ins t)) analyticAt_const one_ne_zero
    exact hol_law (band_open continuous_const r) af ar agree (fun _ => by simp) ap
      (fun _ _ => analyticAt_const) _ (ins t)
  obtain ⟨D,B,pd,cover⟩ := cover_patch A ca pa (RotationSeries.Patch.periodic per (fun _ => rfl)) loc
  let X := fun t : ℂ => ((t,0):Angles)
  have rot (t : ℝ) : P (X t) = X (t+((2*π*α:ℝ):ℂ)) := by
    change P (A t) = _
    rw [ae,agree,eq]
    simp [X,embedPoint]
  obtain ⟨δ,pos,shift⟩ := hol_shift (X := X) (fun t => analyticAt_id.prod analyticAt_const)
    ax (fun z => by simp [X,Prod.mk_add_mk]) per rot
  let N := max 2 B
  have hn : 2 ≤ N := le_max_left _ _
  refine ⟨P,min δ (D/2),N,N,D/4,by positivity,hn,by linarith,by positivity,per,agree,?_,?_⟩
  · intro z hz
    simpa [X] using shift z (lt_min_iff.mp hz).1
  intro z hz y hy
  have dist' : dist ((z,0):Angles) (A z.re) ≤ D/2 := by
    rw [Prod.dist_eq]
    apply max_le
    · change dist z (z.re:ℂ) ≤ D/2
      rw [Complex.dist_of_re_eq (by simp)]
      simpa [Real.dist_eq] using (lt_min_iff.mp hz).2.le
    · simp [A]; positivity
  have mem : y ∈ closedBall (A z.re) D := mem_closedBall.mpr
    ((dist_triangle _ ((z,0):Angles) _).trans (by linarith [mem_closedBall.mp hy]))
  have patch := (cover z.re y mem).mono (le_max_right 2 B)
  exact ⟨patch.dp,patch.dd,by simpa using patch.law,patch.ret,patch.second⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow

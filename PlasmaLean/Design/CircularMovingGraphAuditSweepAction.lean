/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSweepPull

/-! # The section action at the two ends of an annular sweep -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology Interval
open Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Persist
namespace Persist
open GraphMetric

namespace BandAction

variable {a : ℝ} {B : Space → Space} {M : Plane → Cyl}

theorem edge (B : Space → Space) (m : ∀ q ∈ cell, ContDiffAt ℝ 2 M q)
    (dt : ∀ q ∈ cell, (fderiv ℝ M q (1,0)).1 = 0)
    {s : ℝ} (ms : s ∈ Icc (0:ℝ) 1)
    (lt : ∀ t, (M (t,s)).1 = 0 ∨ (M (t,s)).1 = 2*π) :
    (∫ t in (0:ℝ)..2*π, pull B M (1,0) (t,s)) =
      action (fun y => A B (0,y)) (fun t => (M (t,s)).2) := by
  unfold action
  apply intervalIntegral.integral_congr
  intro t ht
  have u : (t,s) ∈ cell := ⟨by rwa [uIcc_of_le two_pi_pos.le] at ht,ms⟩
  have df := ((m _ u).snd.fst.differentiableAt (by norm_num)).hasFDerivAt
  have dr := (df.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t s))).deriv
  have per (p : Plane) : A B (2*π,p) = A B (0,p) := by
    simp [A,vertical,rho,density,angular,position,circle]
  have e : A B (M (t,s)) = A B (0,(M (t,s)).2) := by
    change A B ((M (t,s)).1,(M (t,s)).2) = _
    rcases lt t with hh|hh
    · rw [hh]
    · rw [hh,per]
  change row (A B) _ _ _ _ + row (C B) _ _ _ _ = _ * deriv _ _
  unfold row
  rw [e,(components (m _ u) (1,0)).2,dt _ u,mul_zero,add_zero]
  exact congrArg (A B (0,(M (t,s)).2) * ·) dr.symm

theorem sweep (d : Window B a) (m : ∀ q ∈ cell, ContDiffAt ℝ 2 M q)
    (h : MapsTo M cell (tube a)) (dt : ∀ q ∈ cell, (fderiv ℝ M q (1,0)).1 = 0)
    (period : Function.Periodic M ((2*π,0):Plane))
    (first : ∀ t, (M (t,0)).1 = 0) (last : ∀ t, (M (t,1)).1 = 2*π)
    (slope : ∀ q ∈ cell, ∃ s : ℝ, fderiv ℝ M q (0,1) =
      (s,s • speedOf B (M q).1 (M q).2))
    (positive : ∀ q ∈ cell, 0 < rho B (M q)) :
    action (fun y => A B (0,y)) (fun t => (M (t,1)).2) =
    action (fun y => A B (0,y)) (fun t => (M (t,0)).2) := by
  rw [← edge B m dt (right_mem_Icc.mpr zero_le_one) (fun t => Or.inr (last t)),
    ← edge B m dt (left_mem_Icc.mpr zero_le_one) (fun t => Or.inl (first t))]
  refine rectangle (b := pull B M (0,1)) (fun q u => pull_smooth d (m q u) (h u) _)
    (fun q u => pull_smooth d (m q u) (h u) _) ?_ ?_
  · intro q u
    obtain ⟨s,e⟩ := slope q u
    have hx := (positive q u).ne'
    apply pull_curl d (m q u) (h u) (dt q u)
    · rw [e]
      change rho B (M q) * (s * (jX B (M q) / rho B (M q))) = jX B (M q) * s
      field_simp
    · rw [e]
      change rho B (M q) * (s * (jY B (M q) / rho B (M q))) = jY B (M q) * s
      field_simp
  · intro s ms
    have ep : Function.Periodic (pull B M (0,1)) ((2*π,0):Plane) := by
      intro q
      have dx : Function.Periodic (radialCoord M) ((2*π,0):Plane) :=
        fun z => congrArg (fun u : Cyl => u.2.1) (period z)
      have dt' : Function.Periodic (timeCoord M) ((2*π,0):Plane) :=
        fun z => congrArg Prod.fst (period z)
      simp only [pull,Pi.add_apply,row,period _,← fderiv_comp_add_right,funext dx,funext dt']
    simpa using ep (0,s)

end BandAction

end Persist
end PlasmaLean.Circular.Construction.Flow

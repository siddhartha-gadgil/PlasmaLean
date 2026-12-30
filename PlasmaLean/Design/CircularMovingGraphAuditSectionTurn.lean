/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditClosedSection
public import PlasmaLean.Design.CircularPersistSeed

/-! # Twist, density and full disk return at every physical amplitude -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl

namespace ReferenceAudit

variable {P : Poly} (s : InteriorSeed P) {d l : ℝ}

/-- This assertion is at physical amplitude l. The preserved area density
may be normalized by a constant without changing its invariance. -/
def Section (l : ℝ) : Prop :=
  let B := l • target P
  let K := band s.f s.r
  let T := lifted s.d (back B (2*π))
  (∃ V, VacuumField V B ∧ ∀ y ∈ Disk s, Travels V B (2*π) y) ∧
  (∀ y ∈ K, Travels s.region B (2*π) (s.d.chart.C y) ∧
    Twists s.d (back B (2*π)) s.σ s.c y ∧
    AnalyticAt ℝ s.d.chart.C y ∧ (fderiv ℝ s.d.chart.C y).det ≠ 0) ∧
  Preserves K T (area s.d (target P)) ∧
  AnalyticOnNhd ℝ s.d.Z univ ∧
  (∀ t, back B (2*π) (s.d.Z t) = s.d.Z (t+s.d.Ω)) ∧
  ∃ (X : ℝ → Plane) (α : ℝ), AnalyticOnNhd ℝ X univ ∧
    (∀ t, X (t+2*π) = X t + (2*π,0)) ∧
    (∀ t, 0 < deriv (fun x => (X x).1) t) ∧
    (∀ t, s.d.chart.C (X t) = s.d.Z (t+α)) ∧
    (∀ t, (X t).2 = s.f (X t).1) ∧
    (∀ t, X t ∈ K) ∧
    (∀ t, T (X t) = X (t+s.d.Ω)) ∧
    0 < s.c ∧ |s.σ| = 1

theorem section_at (vac : VacuumField domain (target P))
    (sub : s.collar ⊆ domain) (la : s.Launched d)
    (disk : ReturnDisk (target P) d) (pl : 0 < l) : Section s l := by
  have dyn : s.Dynamics (target P) := by
    have h := s.dynamics (l := 1) one_pos (vac.smul 1) sub
      (fun _ _ => by simp [s.pe.le])
    simpa only [one_smul,inv_one] using h
  obtain ⟨X,α,an,per,der,coord,graph,bandX,eq,_,_,c,sg,tau⟩ :=
    AxisAudit.reference_curve s
  have ret (t) : back (target P) (2*π) (s.d.Z t) = s.d.Z (t+s.d.Ω) := by
    rw [(seed_back s.F (s.launch t)).self_of_nhds]
    simpa only [mul_div_cancel₀ _ two_pi_pos.ne'] using s.d.turn.rot t
  have act (t) : lifted s.d (back (target P) (2*π)) (X t) = X (t+s.d.Ω) := by
    refine lifted_eq s.d ⟨s.ins (bandX _),?_,?_⟩
    · rw [coord,coord,ret,add_right_comm]
    · rw [eq,dist_self]; norm_num
  have smooth : AnalyticOnNhd ℝ s.d.Z univ := by
    have z : s.d.Z = fun t => s.d.chart.C (X (t-α)) := by
      funext t
      rw [coord,sub_add_cancel]
    rw [z]
    intro t _
    exact (tau _ (bandX (t-α))).1.comp (f := fun x => X (x-α))
      ((an (t-α) trivial).comp (f := fun x => x-α) (analyticAt_id.sub analyticAt_const))
  unfold Section
  dsimp only
  rw [back_scale pl]
  refine ⟨?_,?_,dyn.2.2.2.2,smooth,ret,X,α,an,per,
    fun t => lt_of_lt_of_le (by norm_num) (der t).1,coord,graph,bandX,act,c,sg⟩
  · obtain ⟨V,b,v,_,go,_⟩ := disk.returns
    have small : Disk s ⊆ ball (0:Plane) d :=
      (curve_compact s.d).filledHull_subset_ball (range_subset_iff.mpr la.1)
    exact ⟨V,v.smul l,fun y hy => travels_scale (go y (small hy)).1 pl⟩
  intro y hy
  obtain ⟨tr,tw⟩ := dyn.2.2.2.1 y hy
  exact ⟨travels_scale tr pl,tw,(tau y hy).1,(tau y hy).2.1⟩
end ReferenceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

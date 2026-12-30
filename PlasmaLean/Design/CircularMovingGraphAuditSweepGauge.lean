/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSweepCylinder

/-! # A periodic vector potential on the solid vacuum tube -/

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

variable {a : ℝ} {B : Space → Space} {q : Cyl}

theorem Window.gauge (d : Window B a) (m : q ∈ tube a) :
    ContDiffAt ℝ 2 (A B) q ∧ ContDiffAt ℝ 2 (C B) q ∧
    partialAt (A B) (0,0,1) q = rho B q ∧
    partialAt (C B) (0,0,1) q = -jX B q ∧
    partialAt (A B) (1,0,0) q - partialAt (C B) (0,1,0) q = -jY B q := by
  have cr (u : Cyl) (mu : u ∈ tube a) := (d.smooth mu).1
  have cx (u : Cyl) (mu : u ∈ tube a) := (d.smooth mu).2.1
  obtain ⟨hr,er⟩ := vertical_smooth cr m
  obtain ⟨hx,ex⟩ := vertical_smooth cx m
  obtain ⟨hg,eg,og⟩ := d.horizontal m
  have sc (v : Cyl) : partialAt (C B) v q =
      partialAt (BandAction.horizontal B) v q - partialAt (vertical (jX B)) v q := by
    unfold partialAt C
    rw [fderiv_sub (hg.differentiableAt (by norm_num)) (hx.differentiableAt (by norm_num))]
    rfl
  refine ⟨hr,hg.sub hx,er,?_,?_⟩
  · rw [sc,og,zero_sub,partialAt,ex]
  let g (z : ℝ) := partialAt (A B) (1,0,0) (q.1,q.2.1,z) +
    partialAt (vertical (jX B)) (0,1,0) (q.1,q.2.1,z) + jY B (q.1,q.2.1,z)
  have dg (z) (mz : z ∈ [[(0:ℝ),q.2.2]]) : HasDerivAt g 0 z := by
    have hz : (q.1,q.2.1,z) ∈ tube a := by
      apply slice m
      rcases mem_uIcc.mp mz with h|h
      · rw [abs_of_nonneg h.1]; exact h.2.trans (le_abs_self _)
      · rw [abs_of_nonpos h.2]; exact (neg_le_neg h.1).trans (neg_le_abs _)
    have st : HasDerivAt (fun t => (t,q.2.1,z)) ((1,0,0):Cyl) q.1 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    have sx : HasDerivAt (fun x => (q.1,x,z)) ((0,1,0):Cyl) q.2.1 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
    have sz : HasDerivAt (fun y => (q.1,q.2.1,y)) ((0,0,1):Cyl) z :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
    have dz := ((d.smooth hz).2.2.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt z sz
    have h := ((d_vertical cr hz st rfl).add (d_vertical cx hz sx rfl)).add dz.differentiableAt.hasDerivAt
    rw [← continuity_equation d.vac q.1 q.2.1 z (d.point hz)]
    exact h
  have const := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := g)
    (f' := fun _ => (0:ℝ)) dg intervalIntegrable_const
  rw [intervalIntegral.integral_zero,eq_comm,sub_eq_zero] at const
  have zero := slice m (z := 0) (by simp)
  simp only [g,A,z_vertical cr zero (v := (1,0,0)) rfl rfl,
    z_vertical cx zero (v := (0,1,0)) rfl rfl,zero_add] at const
  rw [sc,eg]
  change partialAt (A B) _ q - _ = _
  unfold A
  linarith

end BandAction

end Persist
end PlasmaLean.Circular.Construction.Flow

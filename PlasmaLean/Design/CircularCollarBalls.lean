/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCollarGlue

/-! # Agreement on half-radius balls centred on an immersed surface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Cauchy

open Metric

variable {K X : Plane → Space} {r : Plane → ℝ} {B : Plane → Space → Space}

theorem half_agree (ds : Differentiable ℝ K) (imm : ∀ p, Function.Injective (fderiv ℝ K p))
    (pr : ∀ x, 0 < r x) (vac : ∀ x, VacuumField (ball (K x) (r x)) (B x))
    (val : ∀ x y, K y ∈ ball (K x) (r x) → B x (K y) = X y)
    (x y : Plane) :
    EqOn (B x) (B y) (ball (K x) (r x/2) ∩ ball (K y) (r y/2)) := by
  intro p hp
  let U := ball (K x) (r x) ∩ ball (K y) (r y)
  have op : IsOpen U := isOpen_ball.inter isOpen_ball
  have ic : IsPreconnected U :=
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have mem : p ∈ U := ⟨ball_subset_ball (half_le_self (pr x).le) hp.1,
    ball_subset_ball (half_le_self (pr y).le) hp.2⟩
  have d : dist (K x) (K y) < r x/2 + r y/2 := by
    have a := mem_ball.mp hp.1
    have b := mem_ball.mp hp.2
    linarith [dist_triangle (K x) p (K y),dist_comm p (K x)]
  have center : ∃ u, K u ∈ U := by
    rcases le_total (r x) (r y) with l|l
    · exact ⟨x,mem_ball_self (pr x),mem_ball.mpr (by linarith)⟩
    · exact ⟨y,mem_ball.mpr (by rw [dist_comm]; linarith),mem_ball_self (pr y)⟩
  obtain ⟨u,hu⟩ := center
  refine vacuum_agree ic ((vac x).mono op inter_subset_left)
    ((vac y).mono op inter_subset_right) ds imm hu ?_ mem
  filter_upwards [(ds.continuous.tendsto u).eventually (op.eventually_mem hu)] with z hz
  exact (val _ _ hz.1).trans (val _ _ hz.2).symm

end Cauchy

end PlasmaLean.Circular.Construction.Flow

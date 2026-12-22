/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingHarmonicVector
public import PlasmaLean.Design.CircularMovingCommonSixFamily

/-! # Complex control of the physical vacuum perturbation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PlasmaLean.Circular.Construction.Flow.Cauchy


theorem collar_extension {S : Set Space} {V W : Space → Space} {δ u N : ℝ}
    (pd : 0 < δ) (v : VacuumField (thickening δ S) V)
    (w : VacuumField (thickening δ S) W)
    (bd : ∀ y ∈ thickening δ S, ‖V y - W y‖ ≤ u^2*N)
    {x : Space} (hx : x ∈ thickening (δ/2) S) :
    ∃ F : Vector3 → Vector3, AnalyticOnNhd ℂ F (ball (liftVector x) (δ/2000)) ∧
    (∀ z ∈ ball (liftVector x) (δ/2000), ‖F z‖ ≤ 2*(u^2*N)) ∧
    ∀ y ∈ ball x (δ/2000), F (liftVector y) = liftVector (V y - W y) := by
  obtain ⟨a,ha,da⟩ := mem_thickening_iff.mp hx
  have sub : ball x (δ/2) ⊆ thickening δ S := by
    intro y hy
    refine mem_thickening_iff.mpr ⟨a,ha,?_⟩
    linarith [dist_triangle y x a, mem_ball.mp hy]
  rw [show δ/2000 = δ/2/1000 by ring]
  exact HarmonicLift.vector_extension (u := V - W)
    (fun y hy => (v.sub w).harmonicOnNhd y (sub hy)) (fun y hy => bd y (sub hy)) (half_pos pd)

end Persist
end PlasmaLean.Circular.Construction.Flow

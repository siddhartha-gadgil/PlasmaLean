/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelAnnuliProjection

/-! # Uniform convexity of squared distance after a linear change of variables -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace ConeGeometry


variable {F : Plane → Space}

private theorem lower_half (c : ContDiff ℝ 2 F) (z : Plane)
    (low : ∀ w, ‖w‖ ≤ ‖fderiv ℝ F z w‖) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r,
      (1/2)*‖y-x‖ ≤ ‖F y-F x‖ := by
  let b : ℝ := 1/2
  have pb : 0 < b := by norm_num [b]
  obtain ⟨r,g,m⟩ := nhds_basis_closedBall.mem_iff.mp
    ((c.continuous_fderiv (by norm_num)).continuousAt (x:=z) (closedBall_mem_nhds _ pb))
  refine ⟨r,g,?_⟩
  intro x hx y hy
  have t := (convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le'
    (fun y _ => c.differentiable (by norm_num) y)
    (φ:=fderiv ℝ F z) (C:=b) (fun y h => by rw [← dist_eq_norm]; exact m h) hx hy
  dsimp [b] at t
  linarith [low (y-x), norm_sub_norm_le (fderiv ℝ F z (y-x)) (F y-F x),
    norm_sub_rev (F y-F x) (fderiv ℝ F z (y-x))]

theorem curved_uniform (c : ContDiff ℝ 2 F) (z : Plane)
    (low : ∀ w, ‖w‖ ≤ ‖fderiv ℝ F z w‖) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ ∀ X : Space, ‖F z-X‖ ≤ ε →
      Curved (closedBall z r) (fun x => ‖F x-X‖^2) (1/8) := by
  obtain ⟨s,q,l⟩ := lower_half c z low
  let b : ℝ := 1/2
  have p : 0 < b := by norm_num [b]
  have cd : ContDiff ℝ 1 (fderiv ℝ F) := c.fderiv_right (by norm_num)
  obtain ⟨K,k⟩ := cd.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall z s) (isCompact_closedBall ..)
  let ε := b^2 / (12*((K:ℝ)+1))
  have pe : 0 < ε := by unfold ε; positivity
  obtain ⟨r,g,h⟩ := nhds_basis_closedBall.mem_iff.mp
    (c.continuous.continuousAt (x:=z) (closedBall_mem_nhds _ pe))
  have sub := closedBall_subset_closedBall (x:=z) (min_le_right r s)
  have e (x : Plane) (hx : x ∈ closedBall z (min r s)) : dist (F x) (F z) ≤ ε :=
    h (closedBall_subset_closedBall (min_le_left _ _) hx)
  refine ⟨min r s,ε,lt_min g q,pe,?_⟩
  intro X j
  apply curved_of_bounds c (convex_closedBall ..) (k.mono sub)
    (fun x hx y hy => l x (sub hx) y (sub hy)) p.le
  intro x hx
  have w : ‖F x-X‖ ≤ 3*ε := by
    rw [← dist_eq_norm]
    rw [← dist_eq_norm] at j
    linarith [dist_triangle (F x) (F z) X,e x hx]
  have t : ε * (12*((K:ℝ)+1)) = b^2 := div_mul_cancel₀ _ (by positivity)
  dsimp [b] at t ⊢
  linarith [mul_le_mul_of_nonneg_right w K.coe_nonneg]

end ConeGeometry
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

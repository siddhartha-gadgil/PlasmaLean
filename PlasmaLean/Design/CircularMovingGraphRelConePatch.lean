/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelConeGeometry

/-! # Uniform squared-distance density bounds on surface charts -/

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
variable {F : Plane → Space} {D : Set Plane}

theorem curved_of_bounds (c : ContDiff ℝ 2 F) (d : Convex ℝ D)
    {X : Space} {k : NNReal} {b m : ℝ}
    (lip : LipschitzOnWith k (fderiv ℝ F) D)
    (low : ∀ x ∈ D, ∀ y ∈ D, b*‖y-x‖ ≤ ‖F y-F x‖)
    (bp : 0 ≤ b) (size : ∀ x ∈ D, 2*‖F x-X‖*k + m ≤ b^2) :
    Curved D (fun x => ‖F x-X‖^2) m := by
  intro x hx
  refine ⟨(2:ℝ) • (innerSL ℝ (F x-X)).comp (fderiv ℝ F x),?_⟩
  intro y hy
  have v := d.inter (convex_closedBall x ‖y-x‖)
  have r : ‖F y-F x-fderiv ℝ F x (y-x)‖ ≤ k * ‖y-x‖ * ‖y-x‖ := by
    refine v.norm_image_sub_le_of_norm_fderiv_le' (fun z _ => c.differentiable (by norm_num) z)
      ?_ ⟨hx,mem_closedBall_self (norm_nonneg _)⟩ ⟨hy,by simp [mem_closedBall,dist_eq_norm]⟩
    intro z hz
    rw [← dist_eq_norm]
    exact (lip.dist_le_mul z hz.1 x hx).trans (mul_le_mul_of_nonneg_left
      (mem_closedBall.mp hz.2) k.coe_nonneg)
  have w := (neg_le_abs _).trans (abs_real_inner_le_norm (F x-X)
    (F y-F x-fderiv ℝ F x (y-x)))
  rw [inner_sub_right] at w
  have q := w.trans (mul_le_mul_of_nonneg_left r (norm_nonneg _))
  have t := pow_le_pow_left₀ (mul_nonneg bp (norm_nonneg _)) (low x hx y hy) 2
  have s := mul_le_mul_of_nonneg_right (size x hx) (sq_nonneg ‖y-x‖)
  have e := norm_add_sq_real (F x-X) (F y-F x)
  rw [show F x-X+(F y-F x) = F y-X by abel] at e
  change ‖F x-X‖^2 + 2 * ⟪F x-X,fderiv ℝ F x (y-x)⟫ + m*‖y-x‖^2 ≤ ‖F y-X‖^2
  linarith only [s,t,q,e]

theorem local_lower (c : ContDiff ℝ 2 F) (z : Plane) (inj : Function.Injective (fderiv ℝ F z)) :
    ∃ b r : ℝ, 0 < b ∧ 0 < r ∧ ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r,
      b*‖y-x‖ ≤ ‖F y-F x‖ := by
  obtain ⟨K,p,a⟩ := (fderiv ℝ F z).toLinearMap.injective_iff_antilipschitz.mp inj
  have pk : 0 < (K:ℝ) := p
  let b := (2 * (K:ℝ))⁻¹
  have pb : 0 < b := by unfold b; positivity
  obtain ⟨r,g,m⟩ := nhds_basis_closedBall.mem_iff.mp
    ((c.continuous_fderiv (by norm_num)).continuousAt (x:=z) (closedBall_mem_nhds _ pb))
  refine ⟨b,r,pb,g,?_⟩
  intro x hx y hy
  have t := (convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le'
    (fun y _ => c.differentiable (by norm_num) y)
    (φ:=fderiv ℝ F z) (C:=b) (fun y h => by rw [← dist_eq_norm]; exact m h) hx hy
  have j : ‖y-x‖ ≤ K * ‖fderiv ℝ F z (y-x)‖ := by
    simpa [dist_eq_norm] using a.le_mul_dist (y-x) 0
  have l : 2*b*‖y-x‖ ≤ ‖fderiv ℝ F z (y-x)‖ := by
    unfold b
    field_simp
    linarith
  linarith [norm_sub_norm_le (fderiv ℝ F z (y-x)) (F y-F x),norm_sub_rev (F y-F x) (fderiv ℝ F z (y-x))]

theorem patch (c : ContDiff ℝ 2 F) (z : Plane) (inj : Function.Injective (fderiv ℝ F z)) :
    ∃ r ε m : ℝ, 0 < r ∧ 0 < ε ∧ 0 < m ∧ ∀ X : Space,
      (∃ y ∈ closedBall z r, ‖F y-X‖ ≤ ε) →
      Curved (closedBall z r) (fun x => ‖F x-X‖^2) m := by
  obtain ⟨b,s,p,q,l⟩ := local_lower c z inj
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
  refine ⟨min r s,ε,b^2/2,lt_min g q,pe,by positivity,?_⟩
  rintro X ⟨y,hy,j⟩
  apply curved_of_bounds c (convex_closedBall ..) (k.mono sub)
    (fun x hx y hy => l x (sub hx) y (sub hy)) p.le
  intro x hx
  have w : ‖F x-X‖ ≤ 3*ε := by
    rw [← dist_eq_norm]
    rw [← dist_eq_norm] at j
    linarith [dist_triangle (F x) (F z) X,dist_triangle (F z) (F y) X,
      dist_comm (F z) (F y),e x hx,e y hy]
  have t : ε * (12*((K:ℝ)+1)) = b^2 := div_mul_cancel₀ _ (by positivity)
  linarith [mul_le_mul_of_nonneg_right w K.coe_nonneg]

end ConeGeometry
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

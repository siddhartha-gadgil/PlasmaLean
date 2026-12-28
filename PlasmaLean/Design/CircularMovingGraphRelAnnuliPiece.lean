/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelAnnuliLocal

/-! # A single neighborhood suffices on each compact injective piece -/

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

private theorem separate (cf : Continuous F) (d : IsCompact D) (i : InjOn F D)
    (q : Plane) {U : Set Plane} (u : U ∈ 𝓝 q) {ε : ℝ} (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 2*δ ≤ ε ∧ (q ∈ D → ∀ y ∈ D, dist (F y) (F q) ≤ 3*δ → y ∈ U) := by
  by_cases w : q ∈ D
  case neg => exact ⟨ε/2,by positivity,by linarith,fun a => (w a).elim⟩
  have cp := (d.diff (isOpen_interior (s:=U))).image cf
  have om : F q ∈ (F '' (D \ interior U))ᶜ := by
    rintro ⟨y,hy,e⟩
    exact hy.2 ((i hy.1 w e).symm ▸ mem_interior_iff_mem_nhds.mpr u)
  obtain ⟨r,a,k⟩ := nhds_basis_closedBall.mem_iff.mp (cp.isClosed.isOpen_compl.mem_nhds om)
  refine ⟨min (ε/2) (r/3),by positivity,by linarith [min_le_left (ε/2) (r/3)],?_⟩
  intro _ y hy t
  have z : F y ∈ closedBall (F q) r := by
    rw [mem_closedBall]
    linarith [min_le_right (ε/2) (r/3)]
  by_contra m
  exact k z ⟨y,⟨hy,fun b => m (interior_subset b)⟩,rfl⟩

/-- Once the image band is thin enough it is inside a single good
neighborhood. The size of the finite cover does not multiply the price. -/
theorem piece_price (c : ContDiff ℝ 2 F) (inj : ∀ q, Function.Injective (fderiv ℝ F q))
    (d : IsCompact D) (i : InjOn F D) (S : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ X : Space, ∀ a b : ℝ, a ≤ b → b ≤ S^2/L^2 →
      (∫ y in D ∩ band F X a b, faceJac F y ∂cellMeasure) ≤ price * (b-a) := by
  choose U u ε p h using fun q => local_price c q (inj q)
  choose δ g e l using fun q => separate c.continuous d i q (u q) (p q)
  obtain ⟨T,j,s⟩ := d.elim_nhds_subcover (fun q => F ⁻¹' ball (F q) (δ q))
    (fun q _ => c.continuous.continuousAt (ball_mem_nhds _ (g q)))
  have es : ∀ᶠ L : ℝ in atTop, ∀ z ∈ T, S^2/L^2 ≤ (δ z)^2 := by
    rw [eventually_all_finset]
    intro z _
    have t : Tendsto (fun L : ℝ => S^2/L^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
    exact (t.eventually (gt_mem_nhds (pow_pos (g z) 2))).mono fun _ e => e.le
  filter_upwards [es] with L k X a b ab sb
  rcases eq_empty_or_nonempty (D ∩ band F X a b) with empty | ⟨x,hx⟩
  · rw [empty,setIntegral_empty]
    exact mul_nonneg price_nonneg (sub_nonneg.mpr ab)
  obtain ⟨q,hq,w⟩ := mem_iUnion₂.mp (s hx.1)
  have v (y) (hy : y ∈ band F X a b) : dist (F y) X ≤ δ q := by
    rw [dist_eq_norm]
    exact le_of_sq_le_sq (hy.2.trans (sb.trans (k q hq))) (g q).le
  have near : dist (F q) X ≤ 2*δ q := by
    have t : dist (F x) (F q) < δ q := w
    linarith [dist_triangle (F q) (F x) X,dist_comm (F q) (F x),v x hx.2]
  have m : MeasurableSet (band F X a b) := by
    have cf := c.continuous
    exact (show Continuous (fun y => ‖F y-X‖^2) by fun_prop).measurable measurableSet_Ioc
  refine h q X (by rw [← dist_eq_norm]; exact near.trans (e q)) a b ab _
    (d.measurableSet.inter m) ((measure_mono inter_subset_left).trans_lt d.measure_lt_top).ne
    ?_ inter_subset_right
  intro y hy
  apply l q (j q hq) y hy.1
  linarith [dist_triangle (F y) X (F q),dist_comm X (F q),v y hy.2]


end ConeGeometry
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

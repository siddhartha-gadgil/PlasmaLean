/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelAnnuliConvexity

/-! # An absolute bound on thin bands in a neighborhood of each point -/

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


local instance : (volume : Measure Plane).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance

def price : ℝ := 8 * factor (1/8)

theorem price_nonneg : 0 ≤ price := by
  unfold price factor
  positivity

/-- No geometric constant enters the price. Both smallness parameters
may depend on the parametrization and on the base point. -/
theorem local_price {F : Plane → Space} (c : ContDiff ℝ 2 F) (q : Plane)
    (inj : Function.Injective (fderiv ℝ F q)) :
    ∃ U ∈ 𝓝 q, ∃ ε : ℝ, 0 < ε ∧ ∀ X : Space, ‖F q-X‖ ≤ ε →
      ∀ a b : ℝ, a ≤ b → ∀ T : Set Plane, MeasurableSet T → volume T ≠ ⊤ →
      T ⊆ U → T ⊆ band F X a b →
      (∫ y in T, faceJac F y ∂cellMeasure) ≤ price * (b-a) := by
  obtain ⟨P,d,h,l⟩ := adapted inj
  let G := F ∘ P.symm
  have cg : ContDiff ℝ 2 G := c.comp P.symm.contDiff
  have low (w : Plane) : ‖w‖ ≤ ‖fderiv ℝ G (P q) w‖ := by
    unfold G
    rw [fderiv_comp _ (c.differentiable (by norm_num) _) (P.symm.differentiableAt),
      P.symm_apply_apply, P.symm.fderiv, ContinuousLinearMap.comp_apply]
    have t := l (P.symm w)
    rw [P.apply_symm_apply] at t
    exact t
  obtain ⟨r,ε,p,e,g⟩ := curved_uniform cg (P q) low
  let D := closedBall (P q) r
  let M := 4 * |P.toContinuousLinearMap.det|
  have m : 0 ≤ M := by unfold M; positivity
  have ma : faceJac F q < M := by unfold M; linarith
  refine ⟨(P ⁻¹' D) ∩ {x | faceJac F x < M},inter_mem ?_ ?_,ε,e,?_⟩
  · exact P.continuous.continuousAt (closedBall_mem_nhds _ p)
  · exact (continuous_area c).continuousAt (gt_mem_nhds ma)
  intro X hx a b ab T mt ft u v
  have near : ‖G (P q)-X‖ ≤ ε := by simpa [G] using hx
  have sub : P '' T ⊆ {y ∈ D | ‖G y-X‖^2 ∈ Ioc a b} := by
    rintro _ ⟨y,t,rfl⟩
    exact ⟨(u t).1,by simpa only [G,Function.comp_apply,P.symm_apply_apply] using
      (show ‖F y-X‖^2 ∈ Ioc a b from v t)⟩
  have f : volume {y ∈ D | ‖G y-X‖^2 ∈ Ioc a b} ≠ ⊤ :=
    ((measure_mono (sep_subset D _)).trans_lt (isCompact_closedBall ..).measure_lt_top).ne
  have j := (measureReal_mono sub f).trans ((g X near).annulus (by norm_num)
    (convex_closedBall ..) (isCompact_closedBall ..) ⟨_,mem_closedBall_self p.le⟩
    (by have cf := cg.continuous; fun_prop) ab)
  rw [measureReal_def,Measure.addHaar_image_continuousLinearEquiv,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)] at j
  have k := (cell_bound T mt).trans (measureReal_mono inter_subset_right ft)
  have bd : (∫ y in T, faceJac F y ∂cellMeasure) ≤ cellMeasure.real T * M := by
    refine (integral_mono_ae (cell_integrable (continuous_area c)).integrableOn
      (integrable_const M) ?_).trans ?_
    · filter_upwards [ae_restrict_mem mt] with y hy
      exact le_of_lt (u hy).2
    rw [setIntegral_const,smul_eq_mul]
  refine bd.trans ((mul_le_mul_of_nonneg_right k m).trans ?_)
  change |P.toContinuousLinearMap.det| * volume.real T ≤ _ at j
  unfold M price
  linarith only [j]


end ConeGeometry
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

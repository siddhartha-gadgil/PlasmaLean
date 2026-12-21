/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCartesianDomain
public import PlasmaLean.Design.CircularCartesianDet
public import PlasmaLean.Design.CircularCartesianFubini

/-! # Cartesian integration of observables of the conductor current -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

open Metric
namespace Mount
variable (m : Mount) {ρ : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

theorem transfer (h : ρ < m.R) (I : ℝ) (F : Space → Space → E)
    (zero : ∀ x, F x 0 = 0)
    (ct : ContinuousOn (fun q : DiskPoint × ℝ =>
      F (m.path q.1 q.2) (m.current ρ I q.1 q.2)) (closedBall 0 ρ ×ˢ Icc 0 (2*π))) :
    Integrable (fun x => F x (m.volumeCurrent ρ I x)) ∧
    (∫ x, F x (m.volumeCurrent ρ I x)) =
      ∫ p in closedBall (0 : DiskPoint) ρ, ∫ t in (0:ℝ)..2*π,
        (m.R + p 0) • F (m.path p t) (m.current ρ I p t) := by
  let f := fun x => F x (m.volumeCurrent ρ I x)
  let g := fun q : DiskPoint × ℝ =>
    (m.R + q.1 0) • F (m.path q.1 q.2) (m.current ρ I q.1 q.2)
  have gc : ContinuousOn g (closedBall 0 ρ ×ˢ Icc 0 (2*π)) :=
    (show Continuous (fun q : DiskPoint × ℝ => m.R + q.1 0) by fun_prop).continuousOn.smul ct
  have ms := parameter_measurable ρ
  have emb := split3_preserving.measurable.measurableEmbedding split3_bijective.injective
  have df : ∀ x ∈ parameterSet ρ,
      HasFDerivWithinAt m.chart (fderiv ℝ m.chart x) (parameterSet ρ) x :=
    fun x _ => (m.chart_smooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
  have inj := m.chart_inj h
  have mc : MeasurableSet (m.conductor ρ) := measurable_image_of_fderivWithin ms df inj
  have eq : EqOn (fun x => |(fderiv ℝ m.chart x).det| • f (m.chart x))
      (g ∘ split3) (parameterSet ρ) := by
    intro x hx
    have pos := disk_radius_pos h (p := (split3 x).1) hx.1
    change 0 < m.R + x 0 at pos
    simp only [f,m.cartesian_det,abs_of_pos pos,m.current_chart h I hx]
    rfl
  have off (x) (hx : x ∉ m.conductor ρ) : f x = 0 := by
    simp only [f,m.current_off I hx,zero]
  constructor
  · have gi : IntegrableOn g (cylinder ρ) :=
      (gc.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set
        (prod_mono Subset.rfl Ico_subset_Icc_self)
    have fi : IntegrableOn f (m.conductor ρ) :=
      (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ms df inj f).mpr
        ((split3_preserving.integrableOn_comp_preimage emb).mpr gi |>.congr_fun eq.symm ms)
    have same : (m.conductor ρ).indicator f = f := by
      funext x
      by_cases hx : x ∈ m.conductor ρ <;> simp [hx,off]
    change Integrable f
    exact same ▸ fi.integrable_indicator mc
  · refine (setIntegral_eq_integral_of_forall_compl_eq_zero off).symm.trans ?_
    rw [conductor,integral_image_eq_integral_abs_det_fderiv_smul volume ms df inj,
      setIntegral_congr_fun ms eq]
    exact (split3_preserving.setIntegral_preimage_emb emb g (cylinder ρ)).trans (disk_fubini gc)

end Mount

end PlasmaLean.Circular.CoilControl

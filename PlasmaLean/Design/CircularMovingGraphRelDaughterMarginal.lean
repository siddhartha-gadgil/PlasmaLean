/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import TauCeti.MeasureTheory.Function.Jacobian.Equiv
public import PlasmaLean.Design.CircularMovingGraphRelDaughterChart

/-! # Laboratory gain by direct integration in the missing centre momentum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

open Collision

namespace ProductChart

variable {out : Space × Space → Direction → Space} (a : ProductChart out)

/-- Push an arbitrary signed event weight to the product and centre variables. -/
def lift (W : Space × Space → ℝ) (d : Space) (z : Space × Space) :=
  a.jac d z * W (a.backward d z)

/-- Lifted weight restricted to actual emission directions. -/
def full (W : Space × Space → ℝ) (y : Draw) := a.lift W y.2 y.1

/-- Laboratory gain after integration of the unobserved coordinates. -/
def marginal (W : Space × Space → ℝ) (y : Space) :=
  ∫ l : Space, ∫ d, a.full W ((y,l),d) ∂isotropic

variable {W : Space × Space → ℝ}

/-- The change of variables formula at fixed ambient emission parameter. -/
theorem integral_lift (W : Space × Space → ℝ) (d : Space) :
    (∫ z, a.lift W d z) = ∫ x, W x := by
  let : (volume : Measure (Space × Space)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have t : Differentiable ℝ (a.equiv d).symm :=
    (a.smooth_fixed d).1.differentiable (by simp)
  have r := TauCeti.integral_comp_equiv_eq_integral_abs_det_fderiv_symm_smul
    volume (φ := a.equiv d) t (fun z => W ((a.equiv d).symm z))
  simp only [Equiv.symm_apply_apply] at r
  exact r.symm

/-- Integrability is preserved for each emission parameter. -/
theorem integrable_lift (h : Integrable W) (d : Space) : Integrable (a.lift W d) := by
  let : (volume : Measure (Space × Space)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have t : Differentiable ℝ (a.equiv d).symm :=
    (a.smooth_fixed d).1.differentiable (by simp)
  have b := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    MeasurableSet.univ (fun z _ => (t z).hasFDerivAt.hasFDerivWithinAt)
    (a.equiv d).symm.injective.injOn W
  rw [Set.image_univ_of_surjective (a.equiv d).symm.surjective,
    integrableOn_univ,integrableOn_univ] at b
  exact b.mp h

/-- The integrated norm is unchanged at each emission parameter. -/
theorem norm_lift (W : Space × Space → ℝ) (d : Space) :
    (∫ z, ‖a.lift W d z‖) = ∫ x, ‖W x‖ := by
  rw [← a.integral_lift (fun x => ‖W x‖) d]
  exact integral_congr_ae (ae_of_all _ fun z =>
    by simp only [lift,norm_mul,Real.norm_of_nonneg (a.jac_pos d z).le])

/-- Measurability of a family restricted to the actual direction sphere. -/
theorem direction_measurable {E : Type} [MeasurableSpace E]
    {b : Space → Space × Space → E} (h : Measurable (Function.uncurry b)) :
    Measurable (fun y : Draw => b y.2 y.1) := by
  have t : Measurable (fun y : Draw => ((y.2 : Space),y.1)) :=
    (measurable_subtypeVal.comp measurable_snd).prodMk measurable_fst
  exact h.comp t

/-- Joint measurability after changing coordinates. -/
theorem full_measurable (m : Measurable W) : Measurable (a.full W) := by
  unfold full lift
  exact (direction_measurable a.smooth_jac.continuous.measurable).mul
    (m.comp (direction_measurable a.smooth_backward.continuous.measurable))

/-- Isotropic averaging preserves integrability of all signed weights. -/
theorem full_integrable (m : Measurable W) (i : Integrable W) :
    Integrable (a.full W) ((volume.prod volume).prod isotropic) := by
  rw [integrable_prod_iff' (a.full_measurable m).aestronglyMeasurable]
  refine ⟨ae_of_all _ fun d => a.integrable_lift i d,?_⟩
  exact (integrable_const (∫ x, ‖W x‖)).congr
    (ae_of_all _ fun d => (a.norm_lift W d).symm)

/-- The laboratory density is integrable for every integrable signed incident weight. -/
theorem marginal_integrable (m : Measurable W) (i : Integrable W) :
    Integrable (a.marginal W) :=
  (a.full_integrable m i).integral_prod_left.integral_prod_left

/-- The laboratory marginal represents the physical product distribution,
including the full angular average, for every bounded measurable test. -/
theorem marginal_test (m : Measurable W) (i : Integrable W)
    {φ : Space → ℝ} (mf : Measurable φ) {C : ℝ} (b : ∀ x, ‖φ x‖ ≤ C) :
    (∫ y, φ y * a.marginal W y) =
      ∫ u : Draw, φ (out u.1 u.2) * W u.1 ∂(volume.prod volume).prod isotropic := by
  have t : Measurable (Function.uncurry out) := by
    have r : Measurable (fun y : Draw => ((y.2 : Space),y.1)) :=
      (measurable_subtypeVal.comp measurable_snd).prodMk measurable_fst
    have e : Function.uncurry out = fun z : Draw => (a.forward z.2 z.1).1 :=
      funext fun z => (a.outcome z.2 z.1).symm
    rw [e]
    exact (a.smooth_forward.continuous.measurable.comp r).fst
  have v : Integrable (fun u : Draw => φ u.1.1 * a.full W u)
      ((volume.prod volume).prod isotropic) :=
    (a.full_integrable m i).bdd_mul (mf.comp measurable_fst.fst).aestronglyMeasurable
      (ae_of_all _ fun _ => b _)
  have w : Integrable (fun u : Draw => W u.1) ((volume.prod volume).prod isotropic) := by
    rw [Measure.volume_eq_prod] at i
    simpa only [mul_one] using i.mul_prod (integrable_const (μ := isotropic) (1:ℝ))
  have u : Integrable (fun z : Draw => φ (out z.1 z.2) * W z.1)
      ((volume.prod volume).prod isotropic) :=
    w.bdd_mul (mf.comp t).aestronglyMeasurable (ae_of_all _ fun _ => b _)
  calc
    _ = ∫ u : Draw, φ u.1.1 * a.full W u ∂(volume.prod volume).prod isotropic := by
      rw [integral_prod _ v,integral_prod _ v.integral_prod_left]
      simp only [marginal,integral_const_mul]
    _ = _ := by
      rw [integral_prod_symm _ v,integral_prod_symm _ u]
      refine integral_congr_ae (ae_of_all _ fun d => ?_)
      have e := a.integral_lift (fun x => φ (out x d) * W x) d
      rw [Measure.volume_eq_prod] at e
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) e
      simp only [full,lift,a.outcome_backward]
      ring

end ProductChart

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

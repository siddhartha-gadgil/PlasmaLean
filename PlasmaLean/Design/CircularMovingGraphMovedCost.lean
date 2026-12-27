/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphTransportGradient
public import PlasmaLean.Design.CircularMovingAngularLift

/-! # Physical energy controls Piola loads on a reference domain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory CoilControl.SmoothBoundary
open scoped RealInnerProductSpace

variable {Ψ : Space ≃ₜ Space} {U : Set Space} {Y : Space → Space} {u : Space → ℝ}
  (h : RegularMove Ψ) (mu : MeasurableSet U)

include h mu

/-- The Piola pullback preserves pairing with the corresponding transported test. -/
theorem RegularMove.flux_test (Y : Space → Space) (cu : ContDiff ℝ 1 u) :
    (∫ y in Ψ '' U, ⟪Y y, gradient (u ∘ Ψ.symm) y⟫) =
      ∫ x in U, ⟪fluxPull Ψ Y x, gradient u x⟫ := by
  have d (x) (_ : x ∈ U) : HasFDerivWithinAt Ψ (fderiv ℝ Ψ x) U x :=
    (h.smooth.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume mu d Ψ.injective.injOn]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,abs_of_pos (h.positive x),fluxPull,real_inner_smul_left,
    inner_gradient_right,inner_gradient_right,
    fderiv_comp _ (cu.differentiable one_ne_zero _) (h.backward.differentiable (by norm_num) _),
    ContinuousLinearMap.comp_apply,h.deriv_symm,Ψ.symm_apply_apply]

/-- Physical null sets pull back to null sets on the reference domain. -/
theorem RegularMove.pull_null {p : Space → Prop}
    (a : ∀ᵐ y ∂volume.restrict (Ψ '' U), p y) : ∀ᵐ x ∂volume.restrict U, p (Ψ x) := by
  apply (ae_restrict_iff' mu).mpr
  have b := (ae_restrict_iff' (Ψ.measurableEmbedding.measurableSet_image' mu)).mp a
  rw [ae_iff] at b ⊢
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (h.backward.differentiable (by norm_num)).differentiableOn b)
  intro x hx
  exact ⟨Ψ x,fun e => hx fun m => e ⟨x,m,rfl⟩,Ψ.symm_apply_apply x⟩

/-- A bound on the distortion of the inverse derivative and volume element
controls the full pulled-back flux in the reference L² space. -/
theorem RegularMove.flux_cost {C : ℝ}
    (bound : ∀ x, |(fderiv ℝ Ψ x).det| * ‖(fderiv ℝ Ψ x).inverse‖^2 ≤ C)
    (m : MemLp Y 2 (volume.restrict (Ψ '' U))) :
    MemLp (fluxPull Ψ Y) 2 (volume.restrict U) ∧
      (∫ x in U, ‖fluxPull Ψ Y x‖^2) ≤ C * ∫ y in Ψ '' U, ‖Y y‖^2 := by
  have d (x) (_ : x ∈ U) : HasFDerivWithinAt Ψ (fderiv ℝ Ψ x) U x :=
    (h.smooth.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt
  have cj := h.smooth.continuous_fderiv (by norm_num)
  have ci : Continuous (fun x => (fderiv ℝ Ψ x).inverse) :=
    continuous_iff_continuousAt.mpr fun x =>
      ((h.invert x).contDiffAt_map_inverse (n := 1)).continuousAt.comp cj.continuousAt
  have my : AEStronglyMeasurable (Y ∘ Ψ) (volume.restrict U) := by
    have a := m.aestronglyMeasurable
    exact ⟨a.mk Y ∘ Ψ, a.stronglyMeasurable_mk.comp_measurable Ψ.measurable,
      h.pull_null mu a.ae_eq_mk⟩
  have ca : Continuous (fun z : (Space →L[ℝ] Space) × Space => z.1 z.2) := by fun_prop
  have mf : AEStronglyMeasurable (fluxPull Ψ Y) (volume.restrict U) :=
    (ContinuousLinearMap.continuous_det.comp cj).aestronglyMeasurable.smul
      (ca.comp_aestronglyMeasurable (ci.aestronglyMeasurable.prodMk my))
  have iy := (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m
  have iw := ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume mu d
    Ψ.injective.injOn (fun y => ‖Y y‖^2)).mp iy).const_mul C
  have cmp (x : Space) : ‖fluxPull Ψ Y x‖^2 ≤ C * (|(fderiv ℝ Ψ x).det| • ‖Y (Ψ x)‖^2) := by
    rw [smul_eq_mul,fluxPull,norm_smul,Real.norm_eq_abs,mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (ContinuousLinearMap.le_opNorm _ _) 2) (sq_nonneg _)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (bound x) (by positivity))
    exact le_of_eq (by ring)
  have i : IntegrableOn (fun x => ‖fluxPull Ψ Y x‖^2) U := by
    refine iw.mono' (mf.norm.aemeasurable.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact cmp x
  refine ⟨(memLp_two_iff_integrable_sq_norm mf).mpr i, ?_⟩
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume mu d Ψ.injective.injOn,
    ← integral_const_mul]
  exact integral_mono i iw cmp

omit h mu in
private theorem test_inner {ν : Measure Space} {v w : Space → Space}
    (mv : MemLp v 2 ν) (mw : MemLp w 2 ν) :
    ⟪mv.toLp v, mw.toLp w⟫ = ∫ x, ⟪v x,w x⟫ ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mv.coeFn_toLp,mw.coeFn_toLp] with x hx hy
  rw [hx,hy]

/-- A transported gradient test costs at most the physical magnetic energy times
the distortion constant and the full reference Dirichlet integral. -/
theorem RegularMove.test_cost {C : ℝ}
    (bound : ∀ x, |(fderiv ℝ Ψ x).det| * ‖(fderiv ℝ Ψ x).inverse‖^2 ≤ C)
    (m : MemLp Y 2 (volume.restrict (Ψ '' U)))
    (cu : ContDiff ℝ 1 u) (ku : HasCompactSupport u) :
    (∫ y in Ψ '' U, ⟪Y y, gradient (u ∘ Ψ.symm) y⟫)^2 ≤
      C * (∫ y in Ψ '' U, ‖Y y‖^2) * dirichlet u := by
  obtain ⟨mf,le⟩ := h.flux_cost mu bound m
  have cg : Continuous (gradient u) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (cu.continuous_fderiv one_ne_zero)
  have kg : HasCompactSupport (gradient u) :=
    (ku.fderiv ℝ).comp_left (show (InnerProductSpace.toDual ℝ Space).symm 0 = 0 by simp)
  have mg : MemLp (gradient u) 2 (volume.restrict U) := cg.memLp_of_hasCompactSupport kg
  have cs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm
    (mf.toLp _) (mg.toLp _)) 2
  rw [sq_abs,mul_pow,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    test_inner mf mg,test_inner mf mf,test_inner mg mg] at cs
  simp only [real_inner_self_eq_norm_sq] at cs
  rw [h.flux_test mu Y cu]
  exact cs.trans (mul_le_mul le (dirichlet_bound cu ku U)
    (integral_nonneg fun _ => sq_nonneg _) ((integral_nonneg fun _ => sq_nonneg _).trans le))

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

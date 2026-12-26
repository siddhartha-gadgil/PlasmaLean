/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSegmentCorrection
public import PlasmaLean.Design.CircularMovingConePull

/-! # Transport of the finite-energy gradient space to the physical domain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

variable {Ψ : Space ≃ₜ Space} {K : Set Space}

variable (h : RegularMove Ψ) (mu : MeasurableSet U) (cp : IsCompact L)
    (fix : ∀ x, x ∉ L → Ψ x = x)

/-- Compact tests transported by the inverse ambient map. -/
def RegularMove.transportTest : potentials →ₗ[ℝ] potentials where
  toFun u := ⟨u.val ∘ Ψ.symm,(test_regularity u).1.comp (h.backward.of_le (by norm_num)),
    (test_regularity u).2.comp_homeomorph Ψ.symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem test_energy (S : Set Space) (u : potentials) :
    ‖testMap S u‖^2 = ∫ y in S, ‖gradient u.val y‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪(testVector S u).val,(testVector S u).val⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testVector_ae S u] with y hy
  rw [hy,real_inner_self_eq_norm_sq]

theorem RegularMove.transportTest_gradient (u : potentials) (y : Space) :
    gradient (h.transportTest u).val y = transported Ψ (gradient u.val) y := by
  change gradient (u.val ∘ Ψ.symm) y = _
  apply ext_inner_right ℝ
  intro v
  rw [transported,ContinuousLinearMap.adjoint_inner_left,inner_gradient_left,inner_gradient_left,
    fderiv_comp y ((test_regularity u).1.differentiable (by norm_num) _)
      (h.backward.differentiable (by norm_num) _),h.deriv_symm]
  rfl

include h cp fix in
private theorem graph_transport_factor :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |(fderiv ℝ Ψ x).det| * ‖(fderiv ℝ Ψ x).inverse.adjoint‖^2 ≤ C := by
  have cj := h.smooth.continuous_fderiv (by norm_num)
  have ci : Continuous (fun x => (fderiv ℝ Ψ x).inverse) :=
    continuous_iff_continuousAt.mpr fun x =>
      ((h.invert x).contDiffAt_map_inverse (n := 1)).continuousAt.comp cj.continuousAt
  obtain ⟨A,ha⟩ := cp.exists_bound_of_continuousOn
    (((ContinuousLinearMap.continuous_det.comp cj).abs.mul
      (((ContinuousLinearMap.adjoint.continuous.comp ci).norm).pow 2)).continuousOn)
  let I := ContinuousLinearMap.id ℝ Space
  refine ⟨max A (|I.det| * ‖I.inverse.adjoint‖^2),
    le_max_of_le_right (by positivity),fun x => ?_⟩
  by_cases m : x ∈ L
  · exact le_max_of_le_left ((le_abs_self _).trans (ha x m))
  have e : (⇑Ψ) =ᶠ[𝓝 x] id := by
    filter_upwards [cp.isClosed.isOpen_compl.mem_nhds (show x ∈ Lᶜ from m)] with y hy
    exact fix y hy
  rw [e.fderiv_eq,fderiv_id]
  exact le_max_right _ _

include mu cp fix in
theorem RegularMove.transportTest_bound :
    ∃ C : ℝ, ∀ u, ‖testMap (Ψ '' U) (h.transportTest u)‖ ≤ C * ‖testMap U u‖ := by
  obtain ⟨C,p,b⟩ := graph_transport_factor h cp fix
  refine ⟨Real.sqrt C,fun u => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  have d (x) (_ : x ∈ U) : HasFDerivWithinAt Ψ (fderiv ℝ Ψ x) U x :=
    (h.smooth.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt
  rw [test_energy,mul_pow,Real.sq_sqrt p,test_energy,← integral_const_mul,
    integral_image_eq_integral_abs_det_fderiv_smul volume mu d Ψ.injective.injOn]
  have m := test_gradient_mem U (test_regularity u).1 (test_regularity u).2
  refine integral_mono_of_nonneg ?_ (((memLp_two_iff_integrable_sq_norm
    m.aestronglyMeasurable).mp m).const_mul C) ?_
  · filter_upwards with x
    rw [Pi.zero_apply,smul_eq_mul]
    positivity
  filter_upwards with x
  rw [smul_eq_mul,h.transportTest_gradient,transported,Ψ.symm_apply_apply]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (ContinuousLinearMap.le_opNorm _ _) 2) (abs_nonneg _)) ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (b x) (sq_nonneg _)

/-- Continuous extension of inverse pullback from compact tests to the energy completion. -/
def RegularMove.transportGradient (U : Set Space) :
    gradientSpace U →L[ℝ] gradientSpace (Ψ '' U) :=
  ((testMap (Ψ '' U)).comp h.transportTest).extendOfNorm (testMap U)

include h mu in
theorem RegularMove.transport_null {p : Space → Prop}
    (a : ∀ᵐ x ∂volume.restrict U, p x) :
    ∀ᵐ y ∂volume.restrict (Ψ '' U), p (Ψ.symm y) := by
  apply (ae_restrict_iff' (Ψ.measurableEmbedding.measurableSet_image' mu)).mpr
  have b := (ae_restrict_iff' mu).mp a
  rw [ae_iff] at b ⊢
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (h.smooth.differentiable (by norm_num)).differentiableOn b)
  intro y hy
  refine ⟨Ψ.symm y,fun e => hy fun m => e ?_,Ψ.apply_symm_apply y⟩
  obtain ⟨x,hx,rfl⟩ := m
  rwa [Ψ.symm_apply_apply]

include h mu cp fix

theorem RegularMove.transportGradient_test (u : potentials) :
    h.transportGradient U (testMap U u) = testMap (Ψ '' U) (h.transportTest u) := by
  unfold transportGradient
  rw [LinearMap.extendOfNorm_eq (testMap_dense U) (h.transportTest_bound mu cp fix)]
  rfl

private theorem transport_test_ae (u : potentials) :
    ∀ᵐ y ∂volume.restrict (Ψ '' U), (h.transportGradient U (testMap U u)).val y =
      transported Ψ (testMap U u).val y := by
  rw [h.transportGradient_test mu cp fix]
  change ∀ᵐ y ∂volume.restrict (Ψ '' U), (testVector _ _).val y =
    transported Ψ (testVector U u).val y
  filter_upwards [testVector_ae _ (h.transportTest u),h.transport_null mu (testVector_ae U u)]
    with y a b
  rw [a,h.transportTest_gradient,transported,transported,b]

/-- The completed transformation agrees almost everywhere with covector transport. -/
theorem RegularMove.transport_ae (v : gradientSpace U) :
    ∀ᵐ y ∂volume.restrict (Ψ '' U), (h.transportGradient U v).val y =
      transported Ψ v.val y := by
  obtain ⟨z,hz,hv⟩ := mem_closure_iff_seq_limit.mp (testMap_dense U v)
  choose u hu using hz
  have a := (continuous_subtype_val.tendsto v).comp hv
  obtain ⟨m,hm,am⟩ := (tendstoInMeasure_of_tendsto_Lp a).exists_seq_tendsto_ae
  have b := (continuous_subtype_val.tendsto (h.transportGradient U v)).comp
    (((h.transportGradient U).continuous.tendsto v).comp (hv.comp hm.tendsto_atTop))
  obtain ⟨n,hn,bn⟩ := (tendstoInMeasure_of_tendsto_Lp b).exists_seq_tendsto_ae
  have e (j : ℕ) : ∀ᵐ y ∂volume.restrict (Ψ '' U), (h.transportGradient U (z j)).val y =
      transported Ψ (z j).val y := by
    rw [← hu j]
    exact transport_test_ae h mu cp fix _
  filter_upwards [h.transport_null mu am,bn,ae_all_iff.mpr e] with y hx hy he
  refine tendsto_nhds_unique hy
    ((((fderiv ℝ Ψ (Ψ.symm y)).inverse.adjoint.continuous.tendsto _).comp
      (hx.comp hn.tendsto_atTop)).congr' ?_)
  exact Eventually.of_forall fun j => (he (m (n j))).symm

theorem RegularMove.transport_memLp (v : gradientSpace U) :
    MemLp (transported Ψ v.val) 2 (volume.restrict (Ψ '' U)) :=
  (Lp.memLp (h.transportGradient U v).val).ae_eq (h.transport_ae mu cp fix v)

/-- Compact gradient corrections preserve exactness and finite energy. -/
theorem RegularMove.transport_add_gradient (v : gradientSpace U) {ζ : Space → ℝ}
    (c : ContDiff ℝ 2 ζ) (k : HasCompactSupport ζ) :
    ∃ w : gradientSpace (Ψ '' U), ∀ᵐ y ∂volume.restrict (Ψ '' U),
      w.val y = transported Ψ v.val y + gradient ζ y := by
  let u : potentials := ⟨ζ,c,k⟩
  refine ⟨h.transportGradient U v + testVector _ u,?_⟩
  filter_upwards [Lp.coeFn_add (h.transportGradient U v).val (testVector _ u).val,
    h.transport_ae mu cp fix v,testVector_ae (Ψ '' U) u] with y a b d
  exact a.trans (congrArg₂ (· + ·) b d)


/-- The physical correction relative to the fixed incident field is a finite-energy
gradient whenever the change of the incident field has a compact primitive. -/
theorem RegularMove.transport_correction (v : gradientSpace U) {ζ : Space → ℝ}
    (c : ContDiff ℝ 2 ζ) (k : HasCompactSupport ζ)
    (d : ∀ y ∈ Ψ '' U, HasFDerivAt ζ (innerSL ℝ (transported Ψ B y - B y)) y) :
    ∃ w : gradientSpace (Ψ '' U), ∀ᵐ y ∂volume.restrict (Ψ '' U),
      w.val y = transported Ψ (B + v.val) y - B y := by
  obtain ⟨w,e⟩ := h.transport_add_gradient mu cp fix v c k
  refine ⟨w,?_⟩
  filter_upwards [e,ae_restrict_mem (Ψ.measurableEmbedding.measurableSet_image' mu)] with y a m
  have eq : gradient ζ y = transported Ψ B y - B y := by
    apply ext_inner_right ℝ
    intro z
    rw [inner_gradient_left,(d y m).fderiv]
    rfl
  rw [a,eq,transported,transported,transported,Pi.add_apply,map_add]
  abel

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

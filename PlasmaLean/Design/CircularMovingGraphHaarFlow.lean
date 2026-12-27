/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphJointODE
public import PlasmaLean.Design.CircularGlobalODE
public import Mathlib.LinearAlgebra.Trace

/-! # Liouville's theorem for global autonomous flows and arbitrary Haar volume -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} {φ : ℝ → E → E}

private theorem det_one {J : ℝ → E →L[ℝ] E} {A : ℝ → E →L[ℝ] E}
    {T : ℝ} (pt : 0 ≤ T) (init : J 0 = ContinuousLinearMap.id ℝ E)
    (ode : ∀ t ∈ Icc (-T) T, HasDerivAt J ((A t).comp (J t)) t)
    (tr : ∀ t, LinearMap.trace ℝ E (A t).toLinearMap = 0) :
    (J T).det = 1 := by
  let b := Module.finBasis ℝ E
  let M (L : E →L[ℝ] E) := LinearMap.toMatrix b b L.toLinearMap
  have h (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun s => (M (J s)).det) 0 t := by
    have a := ode t ⟨(neg_nonpos.mpr pt).trans ht.1,ht.2⟩
    have trM : ∑ i, M (A t) i i = 0 := by
      have z := tr t
      rw [LinearMap.trace_eq_matrix_trace _ b] at z
      exact z
    rw [← zero_mul (M (J t)).det,← trM]
    apply Liouville.jacobi (A := M (A t)) (J := fun u => M (J u))
    intro i j
    have d := a.clm_apply (hasDerivAt_const t (b j))
    rw [map_zero,add_zero] at d
    have p := (b.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t d
    unfold M
    rw [← LinearMap.toMatrix_comp b b b]
    simp only [LinearMap.toMatrix_apply]
    exact p
  change LinearMap.det (J T).toLinearMap = 1
  rw [← LinearMap.det_toMatrix b]
  have one : (M (J 0)).det = 1 := by
    rw [init]
    change (LinearMap.toMatrix b b (LinearMap.id : E →ₗ[ℝ] E)).det = 1
    simp
  rcases pt.eq_or_lt with e|p
  · subst T; exact one
  obtain ⟨_,_,eq⟩ := exists_hasDerivAt_eq_slope (fun s => (M (J s)).det) (fun _ => 0) p
    (fun s hs => (h s hs).continuousAt.continuousWithinAt)
    (fun s hs => h s (Ioo_subset_Icc_self hs))
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp eq.symm).resolve_right (sub_pos.mpr p).ne')).trans one

/-- The autonomous flow of a trace-free velocity derivative preserves each
additive Haar measure at every real time. -/
theorem haar_flow [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (hf : ContDiff ℝ 1 f) (start : ∀ x, φ 0 x = x)
    (ode : ∀ x t, HasDerivAt (fun u => φ u x) (f (φ t x)) t)
    (tr : ∀ x, LinearMap.trace ℝ E (fderiv ℝ f x).toLinearMap = 0)
    (t : ℝ) : MeasurePreserving (φ t) μ μ := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have inv (s : ℝ) (x : E) : φ (-s) (φ s x) = x := by
    have d (r : ℝ) : HasDerivAt (fun u => φ (u+s) x) (f (φ (r+s) x)) r :=
      HasDerivAt.comp_add_const r s (ode x (r+s))
    have e := GlobalODE.unique hf (ode (φ s x)) d (by simp [start])
    simpa [start] using congrFun e (-s)
  have joint := (joint_differentiable hf start ode).continuous
  have meas (s : ℝ) : Measurable (φ s) :=
    (joint.comp (continuous_const (y := s) |>.prodMk continuous_id)).measurable
  let e (s : ℝ) : E ≃ᵐ E :=
    { toFun := φ s
      invFun := φ (-s)
      left_inv := inv s
      right_inv := fun x => by simpa using inv (-s) x
      measurable_toFun := meas s
      measurable_invFun := meas (-s) }
  have forward (s : ℝ) (hs : 0 ≤ s) : MeasurePreserving (φ s) μ μ := by
    have d (x : E) : HasFDerivAt (φ s) (fderiv ℝ (φ s) x) x ∧
        (fderiv ℝ (φ s) x).det = 1 := by
      obtain ⟨J,z,dx,v⟩ := FlowVariation.autonomous hf joint start ode x hs
      rw [dx.fderiv]
      exact ⟨dx,det_one (A := fun r => fderiv ℝ f (φ r x)) hs z v (fun _ => tr _)⟩
    refine ⟨meas s,?_⟩
    ext S hS
    rw [Measure.map_apply (meas s) hS]
    have a := lintegral_abs_det_fderiv_eq_addHaar_image μ (meas s hS)
      (fun x _ => (d x).1.hasFDerivWithinAt) (e s).injective.injOn
    have det (x : E) := (d x).2
    have sur : Function.Surjective (φ s) := (e s).surjective
    simpa [det,image_preimage_eq S sur] using a
  rcases le_total 0 t with h|h
  · exact forward t h
  have r : MeasurePreserving (φ (- -t)) μ μ :=
    MeasurePreserving.symm (e (-t)) (forward (-t) (neg_nonneg.mpr h))
  simpa only [neg_neg] using r

end PlasmaLean.Circular.Construction.Flow.Persist.Bath

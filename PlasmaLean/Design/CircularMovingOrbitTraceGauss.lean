/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitTraceLift

/-! # Angular traces of locally classical weak gradients -/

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

variable {W : Space → Space} {i : CurvedFace} {e : Plane} {Ω : Set Space}


/-- The sign in Gauss' formula on one isolated face. -/
def FaceRule (i : CurvedFace) (U : Set Space) :=
  MeasurableSet U ∧ U ⊆ closure (interior U) ∧
  ∃ (O : Set Space) (σ : ℝ), IsOpen O ∧ range i.toTestFace.map ⊆ O ∧ σ ≠ 0 ∧
    ∀ Z : Space → Space, ContDiff ℝ 1 Z → HasCompactSupport Z → tsupport Z ⊆ O →
      (∫ x in U, fieldDiv Z x) = σ * ∫ q, flux i Z q ∂cellMeasure

theorem FaceRule.load (h : FaceRule i U) (op : IsOpen Ω) (inc : range i.toTestFace.map ⊆ Ω)
    (e : Plane) (k : FaceMode) :
    ∃ f : gradientSpace U →L[ℝ] ℝ, ∀ (v : gradientSpace U) (W : Space → Space),
      ContDiff ℝ 1 W → (∀ᵐ x ∂volume.restrict U, x ∈ Ω → v.val x = W x) →
      (∀ x ∈ interior U ∩ Ω, fieldCurl W x = 0) → f v = realLoad (tangentValue i e W) k := by
  obtain ⟨mu,reg,O,σ,o,s,n,rule⟩ := h
  obtain ⟨A,ca,ka,sub,a⟩ := angular_lift (op.inter o) (subset_inter inc s) e k
  have m := curl_L2 ca ka U
  refine ⟨σ⁻¹ • (innerSL ℝ (m.toLp (fieldCurl A))).comp (gradientSpace U).subtypeL,
    fun v W cw eq curl => ?_⟩
  let Z := fun y => cross (A y) (W y)
  have c : ContDiff ℝ 1 A := ca.of_le (by norm_num)
  have cz : ContDiff ℝ 1 Z := (crossBilinear.contDiff.comp c).clm_apply cw
  have sz : tsupport Z ⊆ tsupport A := by
    apply closure_mono
    intro y hy
    exact fun h => hy (by simp [Z,show A y = 0 from h,cross_zero_left''])
  have kz := ka.isCompact.of_isClosed_subset (isClosed_tsupport Z) sz
  have cc : Continuous (fieldCurl W) := by
    have da := cw.continuous_fderiv one_ne_zero
    unfold fieldCurl curlOp
    fun_prop
  have z : EqOn (fieldCurl W) 0 (closure (interior U ∩ Ω)) :=
    (show EqOn (fieldCurl W) 0 (interior U ∩ Ω) from curl).closure cc continuous_const
  have pair : ⟪m.toLp (fieldCurl A),v.val⟫ = ∫ x in U, fieldDiv Z x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [m.coeFn_toLp,eq,ae_restrict_mem mu] with x ax ex mx
    rw [ax,show fieldDiv Z x = _ from curl_div_pair c cw x]
    by_cases p : x ∈ tsupport A
    · have q := (sub p).1
      rw [ex q,z (op.closure_inter ⟨reg mx,q⟩),Pi.zero_apply,inner_zero_left,sub_zero]
    have d := notMem_tsupport_iff_eventuallyEq.mp p
    simp [fieldCurl,d.fderiv_eq,image_eq_zero_of_notMem_tsupport p,Pi.zero_def,curlOp,
      PiLp.inner_apply,Fin.sum_univ_three]
  change σ⁻¹ * ⟪m.toLp (fieldCurl A),v.val⟫ = _
  rw [pair,rule Z cz kz (sz.trans (sub.trans inter_subset_right)),inv_mul_cancel_left₀ n]
  exact a W cw.continuous

theorem FaceRule.coeff (h : FaceRule i U) (op : IsOpen Ω) (inc : range i.toTestFace.map ⊆ Ω)
    {v : gradientSpace U} (cw : ContDiff ℝ 1 W)
    (eq : ∀ᵐ x ∂volume.restrict U, x ∈ Ω → v.val x = W x)
    (curl : ∀ x ∈ interior U ∩ Ω, fieldCurl W x = 0)
    (T : TangentialTrace U (coordinate i e)) (k : FaceMode) :
    T.coeff k v = realLoad (tangentValue i e W) k := by
  obtain ⟨f,a⟩ := h.load op inc e k
  rw [← a v W cw eq curl]
  apply (testMap_dense U).induction_on (p := fun w => T.coeff k w = f w) v
    (isClosed_eq (T.coeff k).continuous f.continuous)
  intro u
  obtain ⟨c,z⟩ := gradient_test (test_regularity u).1
  have r : coordinate i e u = tangentValue i e (gradient u.val) := by
    funext q
    rw [coordinate,tangentValue,inner_gradient_left,
      fderiv_comp q ((test_regularity u).1.differentiable (by norm_num) _)
        (show DifferentiableAt ℝ i.toTestFace.map q from (i.ak q trivial).differentiableAt)]
    rfl
  rw [T.test,r]
  exact (a _ _ c ((testVector_ae U u).mono fun _ e _ => e) (fun x _ => z x)).symm

theorem RealizedCoordinates.classical {v : gradientSpace U} (r : RealizedCoordinates i v)
    (h : FaceRule i U) (op : IsOpen Ω) (inc : range i.toTestFace.map ⊆ Ω)
    (cw : ContDiff ℝ 1 W) (eq : ∀ᵐ x ∂volume.restrict U, x ∈ Ω → v.val x = W x)
    (curl : ∀ x ∈ interior U ∩ Ω, fieldCurl W x = 0) (e : Plane) :
    ∃ x : ScalarModes, synthesis 18 x = tangentValue i e W := by
  obtain ⟨T,x,b⟩ := r e
  exact ⟨x,realLoad_unique (synthesis_continuous (by norm_num) x) (synthesis_periodic x)
    (tangentValue_cont cw.continuous) tangentValue_periodic
    (funext fun k => (b k).trans (h.coeff op inc cw eq curl T k))⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

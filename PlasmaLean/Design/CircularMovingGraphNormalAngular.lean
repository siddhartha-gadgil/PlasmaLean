/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphNormalCurl

/-! # Weak directional derivatives of scalar angular components -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

variable (P : AmbientShift) {U : Set Space}

open scoped ContDiff

variable {φ : Space → ℝ} {Z : Space → Space}

/-- Pairing a local continuous coefficient with an energy field against a test weight. -/
theorem weighted_integrable (c : Continuous φ) (k : HasCompactSupport φ) (z : Continuous Z)
    (v : gradientSpace U) : IntegrableOn (fun x => φ x * ⟪Z x,v.val x⟫) U := by
  apply (integrable_pair (c.smul z) k.smul_right v).congr
  filter_upwards with x
  exact real_inner_smul_left _ _ _

/-- Scalar directional derivative of a test weight along the ambient generator. -/
def angular (φ : Space → ℝ) (x : Space) := fderiv ℝ φ x (P.generator x)

theorem angular_cont (c : ContDiff ℝ 1 φ) : Continuous (P.angular φ) :=
  (c.continuous_fderiv one_ne_zero).clm_apply P.generator_regular.continuous

theorem angular_support (k : HasCompactSupport φ) : HasCompactSupport (P.angular φ) := by
  apply HasCompactSupport.of_support_subset_isCompact k.isCompact
  intro x hx
  by_contra h
  have z := notMem_tsupport_iff_eventuallyEq.mp h
  exact hx (by simp [angular,z.fderiv_eq,Pi.zero_def])

theorem transport_mul (c : ContDiff ℝ 1 φ) (z : ContDiff ℝ 1 Z) (x : Space) :
    P.transportTest (φ • Z) x = P.angular φ x • Z x + φ x • P.transportTest Z x := by
  rw [transportTest,show fderiv ℝ (φ • Z) x = _ from
    ((c.differentiable one_ne_zero x).hasFDerivAt.smul
      (z.differentiable one_ne_zero x).hasFDerivAt).fderiv]
  simp only [transportTest,angular,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply]
  change fieldDiv P.generator x • (φ x • Z x) + _ -
    fderiv ℝ P.generator x (φ x • Z x) = _
  rw [map_smul]
  module

/-- Weighted scalar angular derivative, in divergence form. -/
def scalarRate (Z : Space → Space) {U : Set Space} (v w : gradientSpace U) (x : Space) :=
  ⟪P.transportTest Z x,v.val x⟫ + ⟪Z x,w.val x⟫

theorem scalarRate_integrable (c : Continuous φ) (k : HasCompactSupport φ) (z : ContDiff ℝ 1 Z)
    (v w : gradientSpace U) : IntegrableOn (fun x => φ x * P.scalarRate Z v w x) U := by
  simp only [scalarRate,mul_add]
  exact (weighted_integrable c k (P.transportTest_cont z) v).add
    (weighted_integrable c k z.continuous w)

/-- Distributional angular derivative of a weak gradient contracted against any
smooth coefficient. It applies to the rows of the elliptic tensor. -/
theorem weak_scalar (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
    (c : ContDiff ℝ 1 φ) (k : HasCompactSupport φ) (sub : tsupport φ ⊆ U)
    (z : ContDiff ℝ 1 Z) {v w : gradientSpace U}
    (hv : HasDerivAt (fun t => P.pullGradient U t v) w 0) :
    (∫ x in U, P.angular φ x * ⟪Z x,v.val x⟫) =
      -(∫ x in U, φ x * P.scalarRate Z v w x) := by
  have s : tsupport (φ • Z) ⊆ tsupport φ := by
    apply closure_mono
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    change φ x • Z x = 0
    rw [hx,zero_smul]
  have h := P.weak_transport mu inv (c.smul z) k.smul_right (s.trans sub) hv
  have e (x) : ⟪(φ • Z) x,w.val x⟫ = φ x * ⟪Z x,w.val x⟫ := real_inner_smul_left _ _ _
  simp_rw [P.transport_mul c z,inner_add_left,real_inner_smul_left,e] at h
  have a := weighted_integrable (P.angular_cont c) (P.angular_support k) z.continuous v
  have b := weighted_integrable c.continuous k (P.transportTest_cont z) v
  have d := weighted_integrable c.continuous k z.continuous w
  rw [integral_add a b] at h
  simp only [scalarRate,mul_add]
  rw [integral_add b d]
  linarith

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist

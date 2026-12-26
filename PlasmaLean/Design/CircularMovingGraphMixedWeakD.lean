/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMixedCoupled

/-! # Weak derivatives with specified representatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

open scoped ContDiff



variable {U V : Set Space} {f g a u v : Space → ℝ} {T : Space}

/-- Distributional directional differentiation with specified representative. -/
def WeakD (U : Set Space) (f u : Space → ℝ) (T : Space) : Prop :=
  ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ U →
    (∫ x in U, fderiv ℝ φ x T * f x) = -(∫ x in U, φ x * u x)

theorem WindowL2.restrict (h : WindowL2 U f) (inc : V ⊆ U) : WindowL2 V f :=
  fun K cp => (h K cp).mono_measure
    (Measure.restrict_mono_set _ (inter_subset_inter inc (Subset.refl K)))

theorem WeakD.add (hu : WeakD U f u T) (hv : WeakD U g v T)
    (mf : WindowL2 U f) (mg : WindowL2 U g) (mu : WindowL2 U u) (mv : WindowL2 U v) :
    WeakD U (f+g) (u+v) T := by
  intro φ c k sub
  simp only [Pi.add_apply,mul_add]
  rw [integral_add (mf.test_deriv c k T) (mg.test_deriv c k T),
    integral_add (WindowL2.test mu c.continuous k) (WindowL2.test mv c.continuous k),
    hu φ c k sub,hv φ c k sub,neg_add]

theorem WeakD.mul (hu : WeakD U f u T) (mf : WindowL2 U f)
    (mu : WindowL2 U u) (ca : ContDiff ℝ 2 a) :
    WeakD U (a*f) (a*u + (fun x => fderiv ℝ a x T)*f) T := by
  let b := fun x => fderiv ℝ a x T
  have cb : Continuous b := (ca.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have m2 := mf.mul cb
  change WeakD U (a*f) (a*u+b*f) T
  intro φ c k sub
  have s : tsupport (φ * a) ⊆ U := by
    refine Subset.trans (closure_mono ?_) sub
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    simp [hx]
  have eq := hu _ (c.mul ca) k.mul_right s
  have e (x) : fderiv ℝ (φ*a) x T * f x =
      fderiv ℝ φ x T * (a*f) x + φ x * (b*f) x := by
    rw [fderiv_mul (c.differentiable (by norm_num) x) (ca.differentiable (by norm_num) x)]
    simp only [add_apply,smul_apply,smul_eq_mul,b,Pi.mul_apply]
    ring
  have r := integral_congr_ae (μ := volume.restrict U) (Eventually.of_forall e)
  have p := r.symm.trans eq
  rw [integral_add ((mf.mul ca.continuous).test_deriv c k T) (m2.test c.continuous k)] at p
  have e' (x) : φ x * (a*u+b*f) x = (φ*a) x * u x + φ x * (b*f) x := by
    simp [mul_add,mul_assoc]
  rw [integral_congr_ae (Eventually.of_forall e'),
    integral_add (WindowL2.test mu (c.continuous.mul ca.continuous) k.mul_right)
      (m2.test c.continuous k)]
  simp only [Pi.mul_apply] at p ⊢
  linarith

theorem WeakD.restrict_eq (h : WeakD U f u T) (mu : MeasurableSet U)
    (inc : V ⊆ U) (e : EqOn g f V) : WeakD V g u T := by
  intro φ c k sub
  have p := h φ c k (sub.trans inc)
  have z (x) (hx : x ∈ U \ V) : x ∉ tsupport φ := mt (@sub x) hx.2
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero mu inc (fun x hx => by
    simp [(notMem_tsupport_iff_eventuallyEq.mp (z x hx)).fderiv_eq,Pi.zero_def]),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero mu inc (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (z x hx)])] at p
  refine Eq.trans ?_ p
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ V
  · rw [e hx]
  simp [(notMem_tsupport_iff_eventuallyEq.mp (mt (@sub x) hx)).fderiv_eq,Pi.zero_def]

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist

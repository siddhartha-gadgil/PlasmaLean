/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphNormalGraph

/-! # Calculus for weak derivatives on a compact collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

open scoped ContDiff

/-- L² bounds on compact windows including those which meet the boundary. -/
def WindowL2 (U : Set Space) (f : Space → ℝ) : Prop :=
  ∀ K : Set Space, IsCompact K → MemLp f 2 (volume.restrict (U ∩ K))

variable {U V : Set Space} {f g a : Space → ℝ} {T : Space}

theorem WindowL2.add (h : WindowL2 U f) (k : WindowL2 U g) : WindowL2 U (f+g) :=
  fun K cp => (h K cp).add (k K cp)

theorem WindowL2.mul (h : WindowL2 U f) (c : Continuous a) : WindowL2 U (a*f) := by
  intro K cp
  obtain ⟨C,b⟩ := cp.exists_bound_of_continuousOn c.continuousOn
  refine MemLp.of_le_mul (c := C) (h K cp)
    (c.aestronglyMeasurable.mul (h K cp).aestronglyMeasurable) ?_
  have m : ∀ᵐ x ∂volume.restrict (U ∩ K), x ∈ K :=
    ae_mono (Measure.restrict_mono_set volume inter_subset_right)
      (ae_restrict_mem cp.measurableSet)
  filter_upwards [m] with x hx
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (b x hx) (norm_nonneg _)

theorem WindowL2.test (h : WindowL2 U f) (c : Continuous a) (k : HasCompactSupport a) :
    IntegrableOn (fun x => a x * f x) U := by
  have m : MemLp ((tsupport a).indicator f) 2 (volume.restrict U) := by
    rw [memLp_indicator_iff_restrict (isClosed_tsupport a).measurableSet.nullMeasurableSet,
      Measure.restrict_restrict (isClosed_tsupport a).measurableSet,inter_comm]
    exact h _ k
  have b : MemLp a 2 (volume.restrict U) := c.memLp_of_hasCompactSupport k
  apply (b.integrable_mul m).congr
  filter_upwards with x
  by_cases hx : x ∈ tsupport a
  · simp [hx]
  simp [image_eq_zero_of_notMem_tsupport hx]

theorem WindowL2.test_deriv (h : WindowL2 U f) (c : ContDiff ℝ 2 a) (k : HasCompactSupport a)
    (T : Space) : IntegrableOn (fun x => fderiv ℝ a x T * f x) U := by
  apply h.test ((c.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  apply HasCompactSupport.of_support_subset_isCompact (k.fderiv ℝ).isCompact
  intro x hx
  by_contra bad
  exact hx (by simp [image_eq_zero_of_notMem_tsupport bad])

theorem EnergyDerivative.add (hf : EnergyDerivative U f T) (hg : EnergyDerivative U g T)
    (mf : WindowL2 U f) (mg : WindowL2 U g) : EnergyDerivative U (f+g) T := by
  obtain ⟨u,mu,hu⟩ := hf
  obtain ⟨v,mv,hv⟩ := hg
  refine ⟨u+v,WindowL2.add mu mv,?_⟩
  intro φ c k sub
  simp only [Pi.add_apply,mul_add]
  rw [integral_add (mf.test_deriv c k T) (mg.test_deriv c k T),
    integral_add (WindowL2.test mu c.continuous k) (WindowL2.test mv c.continuous k),
    hu φ c k sub,hv φ c k sub,neg_add]

/-- Product rule with a C² coefficient, preserving control at the boundary. -/
theorem EnergyDerivative.mul (hf : EnergyDerivative U f T)
    (mf : WindowL2 U f) (ca : ContDiff ℝ 2 a) : EnergyDerivative U (a*f) T := by
  obtain ⟨u,mu,hu⟩ := hf
  let b := fun x => fderiv ℝ a x T
  have cb : Continuous b := (ca.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have m1 := WindowL2.mul mu ca.continuous
  have m2 := mf.mul cb
  refine ⟨a*u + b*f,m1.add m2,?_⟩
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

/-- Localize a represented derivative to a smaller integration domain. -/
theorem EnergyDerivative.restrict_eq (hf : EnergyDerivative U f T) (mu : MeasurableSet U)
    (inc : V ⊆ U) (e : EqOn g f V) : EnergyDerivative V g T := by
  obtain ⟨u,m,h⟩ := hf
  refine ⟨u,fun K cp => (m K cp).mono_measure
    (Measure.restrict_mono_set _ (inter_subset_inter inc (Subset.refl K))),?_⟩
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

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRegularityWeak

/-! # Angular generators and interior divergence tests -/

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

/-- The infinitesimal vector field of an angular action. -/
def generator (x : Space) : Space := fderiv ℝ (Function.uncurry P.move) (0,x) (1,0)

theorem generator_regular : ContDiff ℝ ∞ P.generator :=
  ((P.smooth.fderiv_right (by simp)).comp (contDiff_const.prodMk contDiff_id)).clm_apply
    contDiff_const

theorem generator_rate (x : Space) :
    HasDerivAt (fun t => P.move t x) (P.generator x) 0 := by
  have h := (P.smooth.differentiable (by simp) (0,x)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) x))
  exact h

variable {Y : Space → Space} (c : ContDiff ℝ 1 Y) (k : HasCompactSupport Y)
  (sub : tsupport Y ⊆ U)

theorem div_support (k : HasCompactSupport Y) : HasCompactSupport (fieldDiv Y) :=
  hasCompactSupport_of_vanish k.isCompact (fieldDiv_vanish (isClosed_tsupport Y)
    (fun _ hx => image_eq_zero_of_notMem_tsupport hx))

include c k sub in
/-- Weak gradient identity for compact tests supported inside the domain. -/
theorem interior_test (u : potentials) :
    (∫ x in U, ⟪Y x,gradient u.val x⟫) = -(∫ x, u.val x * fieldDiv Y x) := by
  have cu : ContDiff ℝ 1 u.val := (test_regularity u).1.of_le (by norm_num)
  have cg : Continuous (gradient u.val) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (cu.continuous_fderiv one_ne_zero)
  have kg : HasCompactSupport (fun x => ⟪Y x,gradient u.val x⟫) := by
    apply HasCompactSupport.of_support_subset_isCompact k.isCompact
    intro x hx
    by_contra h
    exact hx (by simp [image_eq_zero_of_notMem_tsupport h])
  have ig : Integrable (fun x => ⟪Y x,gradient u.val x⟫) :=
    (c.continuous.inner cg).integrable_of_hasCompactSupport kg
  have idiv : Integrable (fun x => u.val x * fieldDiv Y x) :=
    (cu.continuous.mul (continuous_fieldDiv c)).integrable_of_hasCompactSupport
      (show HasCompactSupport (u.val * fieldDiv Y) from (div_support k).mul_left)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport Y from mt (@sub x) hx)]),
    ← add_eq_zero_iff_eq_neg,← integral_add ig idiv]
  refine Eq.trans ?_ (integral_fieldDiv_eq_zero (cu.smul c) k.smul_left)
  apply integral_congr_ae
  filter_upwards with x
  change _ = fieldDiv (fun y => u.val y • Y y) x
  rw [fieldDiv_smul (cu.differentiable one_ne_zero x) (c.differentiable one_ne_zero x),
    QSRank.along,real_inner_comm,inner_gradient_left]

/-- Time derivative of a translated test potential paired with a fixed compact weight. -/
theorem integral_comp_rate (u : potentials) {g : Space → ℝ} (cg : Continuous g)
    (kg : HasCompactSupport g) :
    HasDerivAt (fun t => ∫ x, u.val (P.move t x) * g x)
      (∫ x, ⟪gradient u.val x,P.generator x⟫ * g x) 0 := by
  have cu : ContDiff ℝ 1 u.val := (test_regularity u).1.of_le (by norm_num)
  let f := fun p : ℝ × Space => u.val (P.move p.1 p.2)
  have cf : ContDiff ℝ 1 f := cu.comp (P.smooth.of_le (by simp))
  let h := fun p : ℝ × Space => fderiv ℝ f p (1,0)
  have ch : Continuous h := (cf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have d (t : ℝ) (x : Space) : HasDerivAt (fun s => u.val (P.move s x)) (h (t,x)) t := by
    have z := (cf.differentiable one_ne_zero (t,x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
    exact z
  have e (x) : ⟪gradient u.val x,P.generator x⟫ = h (0,x) := by
    have z := (cu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 (P.generator_rate x)
    rw [inner_gradient_left]
    simpa only [P.zero] using z.unique (d 0 x)
  simp_rw [e]
  let I := Icc (-1:ℝ) 1
  obtain ⟨C,b⟩ := (isCompact_Icc.prod kg.isCompact).exists_bound_of_continuousOn
    (s := I ×ˢ tsupport g) ch.continuousOn
  have i : Integrable (fun x => C * ‖g x‖) :=
    (cg.integrable_of_hasCompactSupport kg).norm.const_mul C
  have a (t : ℝ) : Continuous (fun x => u.val (P.move t x) * g x) :=
    (cu.continuous.comp (P.regular t).continuous).mul cg
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => u.val (P.move t x) * g x) (F' := fun t x => h (t,x) * g x)
    (s := I) (Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun t => (a t).aestronglyMeasurable)
    ((a 0).integrable_of_hasCompactSupport (show HasCompactSupport
      ((u.val ∘ P.move 0) * g) from kg.mul_left))
    (((ch.comp (continuous_const.prodMk continuous_id)).mul cg).aestronglyMeasurable)
    ?_ i (Eventually.of_forall fun x t _ => (d t x).mul_const (g x))).2
  filter_upwards with x t ht
  rw [norm_mul]
  by_cases hx : x ∈ tsupport g
  · exact mul_le_mul_of_nonneg_right (b (t,x) ⟨ht,hx⟩) (norm_nonneg _)
  simp [image_eq_zero_of_notMem_tsupport hx]

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist

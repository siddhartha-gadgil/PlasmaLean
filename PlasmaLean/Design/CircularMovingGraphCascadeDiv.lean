/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCascadeFlux

/-! # Representatives of the divergence in a compact window -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

open scoped ContDiff




open Metric


variable {U K V : Set Space} {P Q : AmbientShift} {v w z : gradientSpace U} {n : ℕ}
    {A : ShapeCoefficient}

open GraphMetric


theorem DivRep.add {f g : gradientSpace U} (hf : DivRep V n f) (hg : DivRep V n g) :
    DivRep V n (f+g) := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨b,hb,eb⟩ := hg
  refine ⟨a+b,ha.add hb,fun u hu => ?_⟩
  obtain ⟨c,k⟩ := test_regularity u
  simp only [inner_add_left,ea u hu,eb u hu,Pi.add_apply,mul_add]
  rw [integral_add (ha.mem.test c.continuous k) (hb.mem.test c.continuous k),neg_add]

theorem DivRep.sub {f g : gradientSpace U} (hf : DivRep V n f) (hg : DivRep V n g) :
    DivRep V n (f-g) := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨b,hb,eb⟩ := hg
  refine ⟨a-b,ha.sub hb,fun u hu => ?_⟩
  obtain ⟨c,k⟩ := test_regularity u
  simp only [inner_sub_left,ea u hu,eb u hu,Pi.sub_apply,mul_sub]
  rw [integral_sub (ha.mem.test c.continuous k) (hb.mem.test c.continuous k),neg_sub]
  ring

theorem DivRep.matrix_field (mu : MeasurableSet U) (inc : V ⊆ U)
    (ca : ContDiff ℝ (↑n+1+1) (⇑A)) (a : VectorH V (n+1) v) :
    DivRep V n (matrix U A v) := by
  let g (i : Fin 3) := fun x => ⟪coordVec i,A x (v.val x)⟫
  have h (i) : WindowH V (n+1) (g i) := by
    have t := a.row_order (dualRow_order (Z := fun _ => coordVec i)
      (show ContDiff ℝ (↑(n+1 : ℕ)+1) (⇑A) by simpa using ca) contDiff_const)
    simpa only [dualRow_pair] using t
  choose f hf ef using fun i => (h i).2 (coordVec i)
  refine ⟨f 0 + f 1 + f 2,((hf 0).add (hf 1)).add (hf 2),fun u sub => ?_⟩
  obtain ⟨c,k⟩ := test_regularity u
  have e (x : Space) : ⟪gradient u.val x,A x (v.val x)⟫ =
      fderiv ℝ u.val x (coordVec 0) * g 0 x + fderiv ℝ u.val x (coordVec 1) * g 1 x +
        fderiv ℝ u.val x (coordVec 2) * g 2 x := by
    simp only [← inner_gradient_left,g]
    have b (y : Space) : y = ⟪coordVec 0,y⟫ • coordVec 0 + ⟪coordVec 1,y⟫ • coordVec 1 +
        ⟪coordVec 2,y⟫ • coordVec 2 := by
      ext i
      fin_cases i <;> simp [coordVec]
    conv_lhs => rw [b (A x (v.val x)),inner_add_right,inner_add_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_smul_right]
    ring
  have ig (i) := (h i).mem.test_deriv c k (coordVec i)
  have jf (i) := (hf i).mem.test c.continuous k
  rw [matrix,compress_test_left,setIntegral_eq_of_subset_of_forall_sdiff_eq_zero mu inc (fun x hx => by
    simp [_root_.gradient,(notMem_tsupport_iff_eventuallyEq.mp (mt (@sub x) hx.2)).fderiv_eq,
      Pi.zero_def])]
  simp only [e,Pi.add_apply,mul_add]
  erw [integral_add ((ig 0).add (ig 1)) (ig 2),integral_add (ig 0) (ig 1),
    integral_add ((jf 0).add (jf 1)) (jf 2),integral_add (jf 0) (jf 1)]
  rw [ef 0 _ c k sub,ef 1 _ c k sub,ef 2 _ c k sub,neg_add,neg_add]

theorem smooth_window {f : Space → ℝ} (c : ContDiff ℝ 1 f) : WindowH V 1 f := by
  have m {w : Space → ℝ} (h : Continuous w) : WindowL2 V w := by
    intro K cp
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr cp.measure_lt_top.ne
    obtain ⟨C,hC⟩ := cp.exists_bound_of_continuousOn h.continuousOn
    exact (MemLp.of_bound (μ := volume.restrict K) h.aestronglyMeasurable C
      (by filter_upwards [ae_restrict_mem cp.measurableSet] with x hx using hC x hx)).mono_measure
      (Measure.restrict_mono_set _ inter_subset_right)
  refine WindowH.one (m c.continuous) fun T => ⟨_,m ((c.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := T))),?_⟩
  intro φ d k sub
  have d1 : ContDiff ℝ 1 φ := d.of_le (by norm_num)
  let Y := fun x => (φ x * f x) • T
  have sp : HasCompactSupport Y :=
    show HasCompactSupport ((φ*f) • fun _ => T) from k.mul_right.smul_right
  have zero := integral_fieldDiv_eq_zero (show ContDiff ℝ 1 Y from (d1.mul c).smul contDiff_const) sp
  have eq (x) : fieldDiv Y x = fderiv ℝ φ x T * f x + φ x * fderiv ℝ f x T := by
    unfold Y
    rw [fieldDiv_smul ((d1.mul c).differentiable one_ne_zero x) (differentiableAt_const _)]
    simp only [QSRank.along,show (fun x => φ x * f x) = φ*f from rfl,
      fderiv_mul (d1.differentiable one_ne_zero x) (c.differentiable one_ne_zero x)]
    simp [fieldDiv,divOp,mul_comm,add_comm]
  rw [← add_eq_zero_iff_eq_neg,← integral_add ((m c.continuous).test_deriv d k T)
    ((m ((c.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := T)))).test
      d.continuous k)]
  simp_rw [← eq]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    have a := mt (@sub x) hx
    simp [eq,image_eq_zero_of_notMem_tsupport a,(notMem_tsupport_iff_eventuallyEq.mp a).fderiv_eq,
      Pi.zero_def])]
  exact zero

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnDepletion
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.ODE.GlobalSolution

/-! # Global survival profiles from the coupled optical depths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace Fuel

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y]

private def profiles (X : Type) [MeasurableSpace X] [TopologicalSpace X] :
    Submodule ℝ (BoundedContinuousFunction X ℝ) where
  carrier := {f | Measurable (fun x => f x)}
  zero_mem' := measurable_const
  add_mem' := fun {f g} (hf : Measurable (fun x => f x)) (hg : Measurable (fun x => g x)) =>
    hf.add hg
  smul_mem' := fun _ _ (hf : Measurable _) => measurable_const.mul hf

private instance complete : CompleteSpace (profiles X) := by
  have : IsClosed (profiles X : Set (BoundedContinuousFunction X ℝ)) := by
    apply IsSeqClosed.isClosed
    intro f g hf h
    apply measurable_of_tendsto_metrizable (f := fun n x => f n x) (fun n => hf n)
    apply tendsto_pi_nhds.mpr
    intro x
    exact ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto g).comp h
  exact IsClosed.completeSpace_coe

private def damp (x : ℝ) := Real.exp (-max x 0)

private theorem damp_one (x) : damp x ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))

private theorem damp_diff (x y : ℝ) : damp x - damp y ≤ |x-y| := by
  have h := Real.add_one_le_exp (max x 0 - max y 0)
  have r := mul_le_mul_of_nonneg_left h (Real.exp_pos (-max x 0)).le
  rw [← Real.exp_add, show -max x 0 + (max x 0 - max y 0) = -max y 0 by ring] at r
  have l : max y 0 - max x 0 ≤ |x-y| := by
    rw [sub_le_iff_le_add]
    refine max_le ?_ (add_nonneg (abs_nonneg _) (le_max_right _ _))
    linarith [neg_le_abs (x-y), le_max_left x (0:ℝ)]
  have s := mul_le_mul_of_nonneg_left l (Real.exp_pos (-max x 0)).le
  have u := mul_le_of_le_one_left (abs_nonneg (x-y)) (damp_one x)
  unfold damp at *
  linarith only [r,s,u]


private theorem md (v : profiles Y) : Measurable fun y => damp (v.val y) := by
  have m : Measurable (fun y => v.val y) := v.property
  exact (m.max measurable_const).neg.exp

variable {ν : Measure Y} [IsProbabilityMeasure ν] {k : X × Y → ℝ} {q : ℝ}

omit [TopologicalSpace X] in
private theorem int (ν : Measure Y) [IsProbabilityMeasure ν] (mk : Measurable k)
    (bk : ∀ z, k z ∈ Icc 0 16.9) (x : X) (v : profiles Y) :
    Integrable (fun y => k (x,y) * damp (v.val y)) ν := by
  refine .of_bound ((mk.comp (measurable_const.prodMk measurable_id)).mul
    (md v)).aestronglyMeasurable 16.9 ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (bk _).1 (show 0 ≤ damp (v.val y) from (Real.exp_pos _).le))]
  exact (mul_le_of_le_one_right (bk _).1 (damp_one _)).trans (bk _).2

variable [DiscreteTopology X]

private def rate (ν : Measure Y) [IsProbabilityMeasure ν] (mk : Measurable k)
    (bk : ∀ z, k z ∈ Icc 0 16.9) (pq : q ∈ Icc 0.009 0.01) (v : profiles Y) :
    profiles X := by
  let f := fun x => q/2 * ∫ y, k (x,y) * damp (v.val y) ∂ν
  have bound (x : X) : ‖f x‖ ≤ 1 := by
    have r : (∫ y, k (x,y) * damp (v.val y) ∂ν) ≤ 16.9 := by
      simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono (int ν mk bk x v) (integrable_const (16.9:ℝ))
          (fun y => (mul_le_of_le_one_right (bk _).1 (damp_one _)).trans (bk _).2)
    have l := integral_nonneg (μ := ν) (f := fun y => k (x,y) * damp (v.val y))
      (fun y => mul_nonneg (bk _).1 (Real.exp_pos _).le)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f x by
      exact mul_nonneg (by linarith [pq.1]) l)]
    unfold f
    exact (mul_le_mul (show q/2 ≤ 0.005 by linarith [pq.2]) r l (by norm_num)).trans
      (by norm_num)
  refine ⟨BoundedContinuousFunction.mkOfBound ⟨f, continuous_of_discreteTopology⟩ 2 ?_, ?_⟩
  · intro x y
    exact (dist_le_norm_add_norm (f x) (f y)).trans (by linarith [bound x,bound y])
  · change Measurable f
    have r : StronglyMeasurable (fun z : X × Y => k z * damp (v.val z.2)) :=
      (mk.mul ((md v).comp measurable_snd)).stronglyMeasurable
    exact measurable_const.mul (r.integral_prod_right' (ν := ν)).measurable

private theorem rate_lip (ν : Measure Y) [IsProbabilityMeasure ν] (mk : Measurable k)
    (bk : ∀ z, k z ∈ Icc 0 16.9) (pq : q ∈ Icc 0.009 0.01) (v w : profiles Y) :
    dist (rate ν mk bk pq v) (rate ν mk bk pq w) ≤ dist v w := by
  change dist (rate ν mk bk pq v).val (rate ν mk bk pq w).val ≤ _
  rw [dist_eq_norm_sub]
  apply (BoundedContinuousFunction.norm_le dist_nonneg).mpr
  intro x
  change ‖q/2 * (∫ y, k (x,y) * damp (v.val y) ∂ν) -
    q/2 * (∫ y, k (x,y) * damp (w.val y) ∂ν)‖ ≤ dist v w
  rw [← mul_sub, ← integral_sub (int ν mk bk x v) (int ν mk bk x w), norm_mul,
    Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ q/2 by linarith [pq.1])]
  have h (y : Y) :
      ‖k (x,y) * damp (v.val y) - k (x,y) * damp (w.val y)‖ ≤ 16.9 * dist v w := by
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (bk _).1, Real.norm_eq_abs]
    refine mul_le_mul (bk _).2 ?_ (abs_nonneg _) (by norm_num)
    have d : |v.val y - w.val y| ≤ dist v w := by
      rw [← Real.dist_eq]
      change _ ≤ dist v.val w.val
      simpa using (BoundedContinuousFunction.lipschitz_eval_const y).dist_le_mul v.val w.val
    refine (abs_le.mpr ⟨?_, damp_diff _ _⟩).trans d
    linarith [damp_diff (w.val y) (v.val y), abs_sub_comm (w.val y) (v.val y)]
  have i := norm_integral_le_of_norm_le_const (μ := ν) (Filter.Eventually.of_forall h)
  simp only [probReal_univ, mul_one] at i
  refine (mul_le_mul_of_nonneg_left i (by linarith [pq.1])).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right pq.2 (dist_nonneg (x := v) (y := w)), dist_nonneg (x := v) (y := w)]

private theorem increasing {f : ℝ → ℝ} {g : ℝ → ℝ}
    (h : ∀ t, HasDerivAt f (g t) t) (p : ∀ t, 0 ≤ g t)
    (z : f 0 = 0) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have m : Monotone f := monotone_of_deriv_nonneg (fun s => (h s).differentiableAt)
    (fun s => by rw [(h s).deriv]; exact p s)
  exact z.symm.trans_le (m ht)

private theorem depth_solution [DiscreteTopology Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (mk : Measurable k) (bk : ∀ z, k z ∈ Icc 0 16.9) (pq : q ∈ Icc 0.009 0.01) :
    ∃ (f : ℝ → profiles X) (g : ℝ → profiles Y),
      f 0 = 0 ∧ g 0 = 0 ∧
      (∀ t x, HasDerivAt (fun r => (f r).val x)
        (q/2 * ∫ y, k (x,y) * damp ((g t).val y) ∂ν) t) ∧
      (∀ t y, HasDerivAt (fun r => (g r).val y)
        (q/2 * ∫ x, k (x,y) * damp ((f t).val x) ∂μ) t) := by
  let F : profiles X × profiles Y → profiles X × profiles Y := fun p =>
    (rate ν mk bk pq p.2, rate μ (mk.comp measurable_swap) (fun z => bk z.swap) pq p.1)
  have lip : LipschitzWith 1 F := by
    apply LipschitzWith.of_dist_le_mul
    intro p r
    rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq]
    exact max_le ((rate_lip ν mk bk pq p.2 r.2).trans (le_max_right _ _))
      ((rate_lip μ (mk.comp measurable_swap) (fun z => bk z.swap) pq p.1 r.1).trans
        (le_max_left _ _))
  let Z := ODE.globalSolution F lip 0
  have dz (t) : HasDerivAt Z (F (Z t)) t := ODE.hasDerivAt_globalSolution F lip 0 t
  refine ⟨fun t => (Z t).1, fun t => (Z t).2, ?_, ?_, ?_, ?_⟩
  · simp [Z]
  · simp [Z]
  · intro t x
    let L := (BoundedContinuousFunction.evalCLM ℝ x (β := ℝ)).comp
      ((profiles X).subtypeL.comp (ContinuousLinearMap.fst ℝ (profiles X) (profiles Y)))
    exact HasFDerivAt.comp_hasDerivAt (F := profiles X × profiles Y) (E := ℝ) (f := Z) (f' := F (Z t)) t L.hasFDerivAt (dz t)
  · intro t y
    let L := (BoundedContinuousFunction.evalCLM ℝ y (β := ℝ)).comp
      ((profiles Y).subtypeL.comp (ContinuousLinearMap.snd ℝ (profiles X) (profiles Y)))
    exact HasFDerivAt.comp_hasDerivAt (F := profiles X × profiles Y) (E := ℝ) (f := Z) (f' := F (Z t)) t L.hasFDerivAt (dz t)

end Fuel

open Fuel

/-- Global existence on the entire requested pulse. The auxiliary Banach
space consists of bounded measurable optical depths, using discrete topology
only to encode bounded functions with the supremum norm. The linear rate
operator acts on their attenuations, so no continuity in velocity is needed. -/
theorem exists_depletion {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q S : ℝ} {k : X × Y → ℝ}
    (scale : q ∈ Icc 0.009 0.01) (duration : S ∈ Icc 0 10)
    (kernel : Measurable k) (range : ∀ z, k z ∈ Icc 0 16.9)
    (average : (∫ z, k z ∂μ.prod ν) ∈ Ico 2.54 2.71)
    (second : (∫ z, k z ^ 2 ∂μ.prod ν) ≤ 27) :
    ∃ u v, Depletion μ ν q S k u v := by
  let : TopologicalSpace X := ⊥
  let : TopologicalSpace Y := ⊥
  let : DiscreteTopology X := ⟨rfl⟩
  let : DiscreteTopology Y := ⟨rfl⟩
  obtain ⟨f,g,f0,g0,df,dg⟩ := depth_solution μ ν kernel range scale
  have pq : 0 ≤ q/2 := by linarith [scale.1]
  have pf (t : ℝ) (ht : 0 ≤ t) (x : X) : 0 ≤ (f t).val x :=
    increasing (fun s => df s x) (fun _ => mul_nonneg pq (integral_nonneg fun _ =>
      mul_nonneg (range _).1 (Real.exp_pos _).le)) (by rw [f0]; rfl) ht
  have pg (t : ℝ) (ht : 0 ≤ t) (y : Y) : 0 ≤ (g t).val y :=
    increasing (fun s => dg s y) (fun _ => mul_nonneg pq (integral_nonneg fun _ =>
      mul_nonneg (range _).1 (Real.exp_pos _).le)) (by rw [g0]; rfl) ht
  refine ⟨fun t x => Real.exp (-(f t).val x), fun t y => Real.exp (-(g t).val y),
    scale, duration, kernel, range, average, second, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    have m : Measurable (fun x => (f t).val x) := (f t).property
    exact ⟨m.neg.exp, fun _ => (Real.exp_pos _).le⟩
  · intro t _
    have m : Measurable (fun y => (g t).val y) := (g t).property
    exact ⟨m.neg.exp, fun _ => (Real.exp_pos _).le⟩
  · intro x
    rw [f0]
    exact (show Real.exp (-(0:ℝ)) = 1 by simp)
  · intro y
    rw [g0]
    exact (show Real.exp (-(0:ℝ)) = 1 by simp)
  · intro t ht x
    have h := (df t x).neg.exp
    simp only [Pi.neg_apply, Fuel.damp, max_eq_left (pg t ht.1 _)] at h
    convert h using 1
    ring
  · intro t ht y
    have h := (dg t y).neg.exp
    simp only [Pi.neg_apply, Fuel.damp, max_eq_left (pf t ht.1 _)] at h
    convert h using 1
    ring

end PlasmaLean.Circular.Construction.Flow.Persist.Burn

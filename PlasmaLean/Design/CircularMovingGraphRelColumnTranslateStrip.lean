/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateMean
public import PlasmaLean.Design.CircularMovingGraphRelColumnAdjointFieldFree

/-! # The spacetime volume of the two moving front strips -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Translate

variable {K : Set (ℝ × Y)} {r : ℝ}

def front (r : ℝ) (z : ℝ × Y) := Change.strip r (z.1,z.2.1)

theorem front_meas (r : ℝ) : Measurable (front r) := by
  unfold front Change.strip
  apply Measurable.ite _ measurable_const measurable_const
  have p : Continuous (fun z : ℝ × Y => z.2.1) := continuous_snd.fst
  exact ((isClosed_le (p.sub continuous_fst).abs continuous_const).union
    (isClosed_le (p.add continuous_fst).abs continuous_const)).measurableSet

theorem front_nonneg (r : ℝ) (z : ℝ × Y) : 0 ≤ front r z := strip_nonneg ..

theorem front_integrable (r : ℝ) (k : IsCompact K) : IntegrableOn (front r) K :=
  IntegrableOn.of_bound k.measure_lt_top (front_meas r).aestronglyMeasurable 1
    (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (front_nonneg _ _)]
      exact strip_le ..)

private theorem line_estimate (pr : 0 ≤ r) (R t : ℝ) :
    (∫ x in Icc (-R) R, Change.strip r (t,x)) ≤ 4*r := by
  let I := Icc (-R) R
  let f (c : ℝ) := (Icc (c-r) (c+r)).indicator (1 : ℝ → ℝ)
  have i (c) : Integrable (f c) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have p (c) (x) : 0 ≤ f c x := indicator_nonneg (fun _ _ => zero_le_one) x
  have a (c) : (∫ x, f c x) = 2*r := by
    unfold f
    rw [integral_indicator_one measurableSet_Icc,Real.volume_real_Icc]
    exact max_eq_iff.mpr (Or.inl ⟨by ring,by linarith⟩)
  have u : IntegrableOn (fun x => Change.strip r (t,x)) I :=
    IntegrableOn.of_bound measure_Icc_lt_top
      ((front_meas r).comp (show Measurable
        (fun x : ℝ => (t,x,(0:Space))) by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (strip_nonneg ..)]
        exact strip_le ..)
  have b (x) : Change.strip r (t,x) ≤ f t x + f (-t) x := by
    unfold Change.strip
    split
    next h =>
      rcases h with h|h
      · obtain ⟨l,j⟩ := abs_le.mp h
        have hx : x ∈ Icc (t-r) (t+r) := ⟨by linarith,by linarith⟩
        have e : f t x = 1 := indicator_of_mem hx _
        rw [e]
        exact le_add_of_nonneg_right (p _ _)
      obtain ⟨l,j⟩ := abs_le.mp h
      have hx : x ∈ Icc (-t-r) (-t+r) := ⟨by linarith,by linarith⟩
      have e : f (-t) x = 1 := indicator_of_mem hx _
      rw [e]
      exact le_add_of_nonneg_left (p _ _)
    exact add_nonneg (p _ _) (p _ _)
  have m := (i t).add (i (-t))
  refine (integral_mono u m.integrableOn b).trans ((setIntegral_le_integral m
    (ae_of_all _ fun _ => add_nonneg (p _ _) (p _ _))).trans_eq ?_)
  simp only [Pi.add_apply,integral_add (i t) (i (-t)),a]
  ring

private theorem box_estimate (pr : 0 ≤ r) (R : ℝ) :
    let I := Icc (-R) R
    let P := closedBall (0:Space) R
    (∫ z in I ×ˢ (I ×ˢ P), front r z) ≤ volume.real I * (4*r*volume.real P) := by
  intro I P
  have k : IsCompact (I ×ˢ P) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have h (t : ℝ) : IntegrableOn (fun y : Y => front r (t,y)) (I ×ˢ P) :=
    IntegrableOn.of_bound k.measure_lt_top
      ((front_meas r).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (front_nonneg ..)]
        exact strip_le ..)
  have e (t) : (∫ y in I ×ˢ P, front r (t,y)) ≤ 4*r*volume.real P := by
    refine (setIntegral_prod _ (h t : IntegrableOn _
      (I ×ˢ P) ((volume : Measure ℝ).prod volume))).trans_le ?_
    change (∫ z in I, ∫ _ in P, Change.strip r (t,z)) ≤ _
    simp only [setIntegral_const,smul_eq_mul,integral_const_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (line_estimate pr _ _) measureReal_nonneg
  have v := front_integrable r (isCompact_Icc.prod k : IsCompact (I ×ˢ (I ×ˢ P)))
  have v' : Integrable (front r) ((volume.restrict I).prod (volume.restrict (I ×ˢ P))) := by
    rw [Measure.prod_restrict]
    exact v
  refine (setIntegral_prod _ (v : IntegrableOn _ _ ((volume : Measure ℝ).prod volume))).trans_le ?_
  refine (integral_mono v'.integral_prod_left (integrableOn_const measure_Icc_lt_top.ne)
    (g:=fun _ => 4*r*volume.real P) e).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul]

/-- The volume of the two moving strips in a fixed compact spacetime
region is linear in their width, including their overlap at launch. -/
theorem front_estimate (k : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 0, (∫ z in K, front r z) ≤ C * r := by
  obtain ⟨R,_,h⟩ := k.isBounded.subset_closedBall_lt 0 0
  let I := Icc (-R) R
  let P := closedBall (0:Space) R
  have u : K ⊆ I ×ˢ (I ×ˢ P) := by
    intro z hz
    have b := mem_closedBall_zero_iff.mp (h hz)
    rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff] at b
    exact ⟨abs_le.mp b.1,abs_le.mp b.2.1,mem_closedBall_zero_iff.mpr b.2.2⟩
  have c : IsCompact (I ×ˢ (I ×ˢ P)) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  refine ⟨volume.real I * (4*volume.real P),by positivity,fun r pr => ?_⟩
  refine (setIntegral_mono_set (front_integrable r c)
    (ae_of_all _ (front_nonneg r)) (Eventually.of_forall fun _ hz => u hz)).trans ?_
  exact (box_estimate pr R).trans_eq (by unfold I P; ring)

end Translate
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change

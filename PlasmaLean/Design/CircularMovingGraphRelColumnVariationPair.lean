/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnVariationMass

/-! # The variation integral in displacement coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Variation

variable {η ε L M : ℝ} {v : ℝ → ℝ} {F K : Y → ℝ}
local instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

/-- A nonnegative displacement kernel. The bound below keeps track
of its actual mass, without assuming it has been normalized. -/
structure KernelAt (η : ℝ) (K : Y → ℝ) : Prop where
  meas : Measurable K
  int : Integrable K
  nonneg : ∀ s, 0 ≤ K s
  off : ∀ s, η < ‖s‖ → K s = 0

theorem kernel_rectangle (p : 0 < η) : KernelAt η (rectangle η η) :=
  ⟨(rectangle_smooth _ _).continuous.measurable,rectangle_integrable p p,rectangle_nonneg p p,
    fun _ l => productKernel_off p l.le⟩

theorem Slot.shift_int (f : Slot L M F) (h : Weight ε v) (p : 0 < ε)
    {s : Y} (d : ‖s‖ ≤ 1) :
    Integrable (fun y => base v y * |F (y+s) - F y|) ∧
      modulus (base v) F s ≤ mass L * (M+M) := by
  have j := (h.major_int p L).mul_const (M+M)
  have b : Measurable (fun y => base v y * |F (y+s)-F y|) :=
    (h.base_cont p).measurable.mul (continuous_abs.measurable.comp
      ((f.meas.comp (measurable_id.add measurable_const)).sub f.meas))
  have i : Integrable (fun y => base v y * |F (y+s)-F y|) := by
    refine j.mono' b.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (h.base_nonneg _) (abs_nonneg _))]
    exact f.increment_bound h d y
  refine ⟨i,(integral_mono i j (f.increment_bound h d)).trans ?_⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (h.major_mass p L) (add_nonneg f.nonneg f.nonneg)

theorem pair_meas (η : ℝ) (m : Measurable F) (c : Measurable (base v)) (k : Measurable K) :
    Measurable (pair η v F K) := by
  have d : Measurable (increment η F) :=
    ((m.comp measurable_snd).sub (m.comp measurable_fst)).div_const η
  exact ((c.comp measurable_fst).mul (k.comp (measurable_snd.sub measurable_fst))).mul
    (continuous_abs.measurable.comp d)

theorem pair_nonneg (h : Weight ε v) (k : KernelAt η K) (F : Y → ℝ) (x : Y × Y) :
    0 ≤ pair η v F K x :=
  mul_nonneg (mul_nonneg (h.base_nonneg _) (k.nonneg _)) (abs_nonneg _)

private theorem shear_pair (p : 0 < η) (v : ℝ → ℝ) (F K : Y → ℝ) (z : Y × Y) :
    pair η v F K (z.1,z.1+z.2) =
      K z.2 * (base v z.1 * |F (z.1+z.2)-F z.1|) / η := by
  simp only [pair,increment,add_sub_cancel_left,abs_div,abs_of_pos p]
  ring

theorem Slot.pair_formula (f : Slot L M F) (h : Weight ε v) (p : 0 < η)
    (q : η ≤ ε) (l : ε ≤ 1) (k : KernelAt η K) :
    Integrable (pair η v F K) ∧
      (∫ x, pair η v F K x) = (∫ s, K s * modulus (base v) F s) / η := by
  have u := p.trans_le q
  let H := fun z : Y × Y => pair η v F K (z.1,z.1+z.2)
  have a := measurePreserving_prod_add (volume : Measure Y) volume
  have m := pair_meas η f.meas (h.base_cont u).measurable k.meas
  have b := f.comparable h p q l
  have j : Integrable H ((volume : Measure Y).prod volume) := by
    apply (integrable_prod_iff' (m.comp a.measurable).aestronglyMeasurable).mpr
    constructor
    · filter_upwards with s
      change Integrable (fun y => pair η v F K (y,y+s))
      simp_rw [shear_pair p v F K (Prod.mk _ s)]
      rcases le_or_gt ‖s‖ η with r|r
      · exact (((f.shift_int h u (r.trans (q.trans l))).1).const_mul (K s)).div_const η
      simp [k.off s r]
    · simp only [Function.comp_apply,Real.norm_of_nonneg (pair_nonneg h k F _)]
      simp_rw [shear_pair p v F K (Prod.mk _ _),integral_div,integral_const_mul]
      exact (b.integrable_kernel k.int k.off).div_const η
  refine ⟨(a.integrable_comp m.aestronglyMeasurable).mp j,?_⟩
  refine (a.integral_comp (MeasurableEquiv.shearAddRight Y).measurableEmbedding
    (pair η v F K)).symm.trans ((integral_prod_symm H j).trans ?_)
  unfold H
  simp_rw [shear_pair p v F K (Prod.mk _ _),integral_div,integral_const_mul]
  rfl

end Variation
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change

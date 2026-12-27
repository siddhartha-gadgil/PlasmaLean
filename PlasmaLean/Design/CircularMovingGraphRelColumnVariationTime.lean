/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnVariationKernel

/-! # Time-dependent pair variations and measurable displacements -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Variation

variable {η ε L M T : ℝ} {v : ℝ → ℝ} {F : ℝ → Y → ℝ} {K : Y → ℝ}

theorem pair_meas_time (η : ℝ) (m : Measurable (Function.uncurry F))
    (b : Measurable (base v)) (k : Measurable K) :
    Measurable (Function.uncurry (fun t => pair η v (F t) K)) := by
  have a : Measurable (fun z : ℝ × Y × Y => F z.1 z.2.1) :=
    m.comp (measurable_fst.prodMk measurable_snd.fst)
  have c : Measurable (fun z : ℝ × Y × Y => F z.1 z.2.2) :=
    m.comp (measurable_fst.prodMk measurable_snd.snd)
  exact ((b.comp measurable_snd.fst).mul
    (k.comp (measurable_snd.snd.sub measurable_snd.fst))).mul
      (continuous_abs.measurable.comp ((c.sub a).div_const η))

theorem A_meas (m : Measurable (Function.uncurry F)) (h : Weight ε v)
    (p : 0 < η) (q : η ≤ ε) : Measurable (fun t => A η v (F t)) :=
  (pair_meas_time η m (h.base_cont (p.trans_le q)).measurable
    (kernel_rectangle p).meas).stronglyMeasurable.integral_prod_right.measurable

section

variable (m : Measurable (Function.uncurry F))
    (f : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Slot L M (F t))
    (h : Weight ε v) (p : 0 < η) (q : η ≤ ε) (l : ε ≤ 1)

include m f h p q l

/-- Joint integrability on the entire time interval and the two copies
of phase space. No compact support in the normal coordinate is required. -/
theorem pair_time (k : KernelAt η K) :
    Integrable (Function.uncurry (fun t => pair η v (F t) K))
      ((volume.restrict (Ioc 0 T)).prod volume) := by
  have c := pair_meas_time η m (h.base_cont (p.trans_le q)).measurable k.meas
  apply (integrable_prod_iff c.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [f] with t ft using (ft.pair_formula h p q l k).1
  simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg (pair_nonneg h k _ _)]
  have g := c.stronglyMeasurable.integral_prod_right (ν:=volume)
  apply Integrable.of_bound g.aestronglyMeasurable ((∫ s, K s) * (mass L * (M+M)) / η)
  filter_upwards [f] with t ft
  rw [Real.norm_of_nonneg (integral_nonneg (pair_nonneg h k (F t)))]
  exact ft.pair_bound h p q l k

theorem A_time :
    IntegrableOn (fun t => A η v (F t)) (Ioc 0 T) :=
  (pair_time m f h p q l (kernel_rectangle p)).integral_prod_left

theorem replace_time (k : KernelAt η K) :
    (∫ t in Ioc 0 T, ∫ x, pair η v (F t) K x) ≤
      slope * (∫ s, K s) * ∫ t in Ioc 0 T, A η v (F t) := by
  have i := (pair_time m f h p q l k).integral_prod_left
  have j := (A_time m f h p q l).const_mul (slope * ∫ s, K s)
  rw [← integral_const_mul]
  apply integral_mono_ae i j
  filter_upwards [f] with t ft using ft.replace h p q l k

/-- The displacement may vary measurably in time. -/
theorem directional_time {s : ℝ → Y} (a : Measurable s)
    (d : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖s t‖ ≤ η) :
    Integrable (Function.uncurry (fun t y => base v y * |F t (y+s t)-F t y|))
      ((volume.restrict (Ioc 0 T)).prod volume) ∧
      (∫ t in Ioc 0 T, modulus (base v) (F t) (s t)) ≤
        slope * η * ∫ t in Ioc 0 T, A η v (F t) := by
  have u := p.trans_le q
  let g := fun t y => base v y * |F t (y+s t)-F t y|
  have b : Measurable (Function.uncurry g) :=
    ((h.base_cont u).measurable.comp measurable_snd).mul (continuous_abs.measurable.comp
      ((m.comp (measurable_fst.prodMk (measurable_snd.add (a.comp measurable_fst)))).sub m))
  have n (t : ℝ) (x : Y) : 0 ≤ g t x :=
    mul_nonneg (h.base_nonneg _) (abs_nonneg _)
  have i : Integrable (Function.uncurry g) ((volume.restrict (Ioc 0 T)).prod volume) := by
    apply (integrable_prod_iff b.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [f,d] with t ft dt using (ft.shift_int h u (dt.trans (q.trans l))).1
    simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg (n _ _)]
    have c := b.stronglyMeasurable.integral_prod_right (ν:=volume)
    apply Integrable.of_bound c.aestronglyMeasurable (mass L * (M+M))
    filter_upwards [f,d] with t ft dt
    rw [Real.norm_of_nonneg (integral_nonneg (n t))]
    exact (ft.shift_int h u (dt.trans (q.trans l))).2
  refine ⟨i,?_⟩
  rw [← integral_const_mul]
  apply integral_mono_ae i.integral_prod_left ((A_time m f h p q l).const_mul _)
  filter_upwards [f,d] with t ft dt using ft.directional h p q l dt

end

end Variation
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change

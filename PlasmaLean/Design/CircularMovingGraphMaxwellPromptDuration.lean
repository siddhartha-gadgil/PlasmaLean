/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptDelayedRelease

/-! # Integrated square of the fraction released -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

namespace Prompt


/-- Elapsed time since a nonnegative release time, clipped at zero. -/
def age (t u : ℝ) := max (t - max u 0) 0

theorem age_bound {t : ℝ} (p : 0 ≤ t) (u : ℝ) : age t u ∈ Icc 0 t :=
  ⟨le_max_right _ _,max_le (sub_le_self _ (le_max_right _ _)) p⟩

theorem age_measurable (t : ℝ) : Measurable (age t) := by
  unfold age
  fun_prop

def both (z : ℝ × ℝ) (s : ℝ) : ℝ :=
  if max z.1 z.2 ≤ s then 1 else 0

theorem duration {t : ℝ} {z : ℝ × ℝ} (p : 0 ≤ z.1) (q : 0 ≤ z.2) :
    (∫ s in Icc 0 t, both z s) = min (age t z.1) (age t z.2) := by
  have e : both z = (Ici (max z.1 z.2)).indicator 1 := by
    ext s
    simp [both,indicator]
  have f : Ici (max z.1 z.2) ∩ Icc 0 t = Icc (max z.1 z.2) t := by
    ext s
    simp only [mem_inter_iff,mem_Ici,mem_Icc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h =>
      ⟨h.1,(p.trans (le_max_left _ _)).trans h.1,h.2⟩⟩
  rw [e,integral_indicator_one measurableSet_Ici,measureReal_def,
    Measure.restrict_apply measurableSet_Ici,f,← measureReal_def,Real.volume_real_Icc,
    age,age,max_eq_left p,max_eq_left q]
  rcases le_total z.1 z.2 with h|h
  · rw [max_eq_right h,min_eq_right (max_le_max (sub_le_sub_left h t) le_rfl)]
  rw [max_eq_left h,min_eq_left (max_le_max (sub_le_sub_left h t) le_rfl)]

theorem released_mass (μ : Measure ℝ) [IsFiniteMeasure μ] {s t : ℝ} (h : s ≤ t) :
    (∫ z, both z s ∂(μ.restrict (Icc 0 t)).prod (μ.restrict (Icc 0 t))) =
      μ.real (Icc 0 s)^2 := by
  have e : (fun z => both z s) = (Iic s ×ˢ Iic s).indicator 1 := by
    ext z
    simp only [both,indicator,mem_prod,mem_Iic,Pi.one_apply,max_le_iff]
  have f : Iic s ∩ Icc 0 t = Icc 0 s := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Icc]
    exact ⟨fun w => ⟨w.2.1,w.1⟩,fun w => ⟨w.2,w.1,w.2.trans h⟩⟩
  rw [e,integral_indicator_one (measurableSet_Iic.prod measurableSet_Iic),measureReal_prod_prod,
    measureReal_def,Measure.restrict_apply measurableSet_Iic,f,← measureReal_def,sq]

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

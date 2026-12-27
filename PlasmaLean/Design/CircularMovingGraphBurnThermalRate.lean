/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphBurnDepletion

/-! # Temperature and event rates from the same reacting distribution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MeasureTheory Set

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q S : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}


def eventRate (μ : Measure X) (ν : Measure Y) (q : ℝ)
    (k : X × Y → ℝ) (u : ℝ → X → ℝ) (v : ℝ → Y → ℝ) (t : ℝ) :=
  q/4 * ∫ z, k z * u t z.1 * v t z.2 ∂μ.prod ν

namespace Depletion
variable (d : Depletion μ ν q S k u v)
include d

theorem fraction {t : ℝ} (ht : t ∈ Icc 0 S) (x : X) :
    u t x ∈ Icc (0.42 : ℝ) 1 := by
  refine ⟨le_trans ?_ (d.lower ht x),d.upper ht x⟩
  rw [neg_mul]
  apply (survival_floor ?_).le
  have b : q*t/2 ≤ 0.05 := by
    linarith only [mul_le_mul d.scale.2 (ht.2.trans d.duration.2) ht.1 (by norm_num)]
  have c : (∫ y, k (x,y) ∂ν) ≤ 16.9 := by
    have ik : Integrable (fun y => k (x,y)) ν :=
      Integrable.of_bound (d.kernel.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (16.9:ℝ) (ae_of_all _ fun y => by
          simp only [Real.norm_eq_abs,abs_of_nonneg (d.range _).1]
          exact (d.range _).2)
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono ik (integrable_const (16.9:ℝ)) (fun y => (d.range (x,y)).2)
  exact (mul_le_mul b c (integral_nonneg fun y => (d.range _).1) (by norm_num)).trans (by norm_num)

theorem rate {t : ℝ} (ht : t ∈ Icc 0 S) :
    0.005715 * Real.exp (-0.067*t) ≤ eventRate μ ν q k u v t ∧
    eventRate μ ν q k u v t < 0.006775 := by
  refine ⟨rate_lower d.kernel (fun z => (d.range z).1) (fun z => (d.range z).2)
    d.average.1 d.average.2.le d.second (d.du t ht).1 (d.dv t ht).1
    (d.upper ht) (d.flip.upper ht) (d.lower ht) (d.flip.lower ht) d.scale.1 d.scale.2 ht.1,?_⟩
  have ik : Integrable k (μ.prod ν) :=
    .of_bound d.kernel.aestronglyMeasurable 16.9 (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (d.range z).1]; exact (d.range z).2)
  have iu := ik.mul_bdd ((d.du t ht).1.comp measurable_fst).aestronglyMeasurable
    (c := 1) (ae_of_all _ fun z => by
      simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg ((d.du t ht).2 _)]
        using d.upper ht z.1)
  have iuv := iu.mul_bdd ((d.dv t ht).1.comp measurable_snd).aestronglyMeasurable
    (c := 1) (ae_of_all _ fun z => by
      simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg ((d.dv t ht).2 _)]
        using d.flip.upper ht z.2)
  have m := integral_mono iuv ik fun z =>
    (mul_le_of_le_one_right (mul_nonneg (d.range z).1 ((d.du t ht).2 z.1))
      (d.flip.upper ht z.2)).trans (mul_le_of_le_one_right (d.range z).1 (d.upper ht z.1))
  have p : 0 < q/4 := by linarith [d.scale.1]
  unfold eventRate
  exact (mul_lt_mul_of_pos_left (m.trans_lt d.average.2) p).trans_le
    (by linarith [d.scale.2])

end Depletion

end PlasmaLean.Circular.Construction.Flow.Persist.Burn

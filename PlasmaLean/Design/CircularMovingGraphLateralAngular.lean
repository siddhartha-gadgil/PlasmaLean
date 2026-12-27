/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphLateralCartesian

/-! # Lateral flux on a backward light cone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Lateral
open Metric Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

def band (g : ℝ × ℝ → ℝ) (t z : ℝ) (q : ℝ × ℝ) :=
  (Ioo 0 (t-|q.2-z|)).indicator (fun s => (t-s)*g (s,q.2)) q.1

theorem band_int {g : ℝ × ℝ → ℝ} {t z T R : ℝ}
    (ht : t ≤ T) (hz : |z|+t ≤ R)
    (ig : IntegrableOn g (Icc 0 T ×ˢ Icc (-R) R)) : Integrable (band g t z) := by
  let E := {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < t - |q.2-z|}
  have m : MeasurableSet E := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst (show Measurable (fun q : ℝ × ℝ => t-|q.2-z|) by fun_prop))
  have l : E ⊆ Icc 0 T ×ˢ Icc (-R) R := by
    intro q h
    change 0 < q.1 ∧ q.1 < t - |q.2-z| at h
    have a := le_abs_self (q.2-z)
    have b := neg_le_abs (q.2-z)
    refine ⟨⟨h.1.le,by linarith [abs_nonneg (q.2-z)]⟩,?_⟩
    constructor <;> linarith [le_abs_self z,neg_le_abs z]
  have i := ig.continuousOn_mul (g := fun q : ℝ × ℝ => t-q.1) (by fun_prop)
    (isCompact_Icc.prod isCompact_Icc)
  exact (i.mono_set l).integrable_indicator m

theorem angular {g : ℝ × ℝ → ℝ} {x : Space} {t : ℝ}
    (i : Integrable (plane g x t)) (j : Integrable (band g t (x 2))) :
    (∫ y in ball x t, g (t-‖y-x‖,y 2)) =
      2*π*∫ s in Ioo 0 t, (t-s)*∫ u in Ioo (x 2-(t-s)) (x 2+(t-s)), g (s,u) := by
  rw [slices x t g i]
  congr 1
  refine Eq.trans ?_ (Eq.trans (integral_prod_symm _ j).symm ((integral_prod _ j).trans ?_))
  · rw [← integral_add_right_eq_self (fun u => ∫ s, band g t (x 2) (s,u)) (x 2)]
    apply integral_congr_ae
    filter_upwards with w
    simp only [band,add_sub_cancel_right]
    rw [integral_indicator measurableSet_Ioo]
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with s
  by_cases h : s ∈ Ioo 0 t
  · rw [indicator_of_mem h,← integral_const_mul,← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with u
    have iff : s ∈ Ioo 0 (t-|u-x 2|) ↔ u ∈ Ioo (x 2-(t-s)) (x 2+(t-s)) := by
      rw [mem_Ioo,mem_Ioo,and_iff_right h.1,lt_sub_comm,abs_lt]
      constructor <;> intro h' <;> constructor <;> linarith
    simp only [band,indicator,iff]
  rw [indicator_of_notMem h]
  apply integral_eq_zero_of_ae
  filter_upwards with u
  exact indicator_of_notMem (fun hs : s ∈ Ioo 0 (t-|u-x 2|) =>
    h ⟨hs.1,hs.2.trans_le (sub_le_self _ (abs_nonneg _))⟩) _

end PlasmaLean.Circular.Construction.Flow.Persist.Lateral

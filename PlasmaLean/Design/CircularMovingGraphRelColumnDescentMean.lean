/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnDescent

/-! # A measurable disk average represents a local planar phase -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone

namespace Column

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {b C : ℝ} {f : X → Space → ℝ}

/-- The disk is fixed, so the extension is measurable without choosing
a representative on a single line or taking a trace there. -/
def diskMean (b : ℝ) (f : X → Space → ℝ) (a : X) (z : ℝ) :=
  if |z| ≤ b-2 then ⨍ v : Tangent in ball 0 1, f a (stack v z) else 0

theorem diskMean_meas (m : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (diskMean b f)) := by
  have v : Measurable (fun p : (X × ℝ) × Tangent => f p.1.1 (stack p.2 p.1.2)) :=
    m.comp ((measurable_fst.comp measurable_fst).prodMk
      (stack_meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  unfold diskMean Function.uncurry
  simp only [average_eq,smul_eq_mul]
  exact Measurable.ite (measurableSet_le (show Measurable (fun y : X × ℝ => |y.2|) by
    simp_rw [← Real.norm_eq_abs]; exact measurable_snd.norm) measurable_const)
    (measurable_const.mul
      (v.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (ball 0 1))).measurable) measurable_const

omit [MeasurableSpace X] in
theorem diskMean_box (f : X → Space → ℝ) (a : X) (z : ℝ) (p : 0 ≤ C)
    (d : ∀ᵐ v ∂volume.restrict (ball (0:Tangent) 1), f a (stack v z) ∈ Icc 0 C) :
    diskMean b f a z ∈ Icc 0 C := by
  rw [diskMean]
  split
  · have e := setAverage_const (measure_ball_pos volume (0:Tangent) zero_lt_one).ne'
      measure_ball_lt_top.ne C
    have i : IntegrableOn (fun _ : Tangent => C) (ball 0 1) :=
      integrableOn_const measure_ball_lt_top.ne
    have l := integral_mono_of_nonneg (d.mono fun _ a => a.1) i (d.mono fun _ a => a.2)
    rw [average_eq,smul_eq_mul] at e ⊢
    exact ⟨mul_nonneg (by positivity) (integral_nonneg_of_ae (d.mono fun _ a => a.1)),
      (mul_le_mul_of_nonneg_left l (by positivity)).trans_eq e⟩
  exact ⟨le_rfl,p⟩

/-- Exceptional sets need not be simultaneous over the continuum of
translations. Joint measurability and Fubini suffice. -/
theorem FlatDensity.pairs (h : FlatDensity μ b f) (m : Measurable (Function.uncurry f)) :
    ∀ᵐ u ∂μ.prod volume, ∀ᵐ v : Tangent, ‖v‖ ≤ 2 → ‖u.2‖ ≤ b-1 →
      f u.1 (u.2+stack v 0) = f u.1 u.2 := by
  have l : Measurable (fun z : Tangent × (X × Space) => f z.2.1 (z.2.2+stack z.1 0)) :=
    m.comp ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).add
        (stack_meas.comp (measurable_fst.prodMk measurable_const))))
  refine (Measure.ae_ae_comm ?_).mp ?_
  · exact (measurableSet_le measurable_fst.norm measurable_const).imp
      ((measurableSet_le (measurable_snd.comp measurable_snd).norm measurable_const).imp
        (measurableSet_eq_fun l (m.comp measurable_snd)))
  filter_upwards with v
  by_cases a : ‖v‖ ≤ 2
  · filter_upwards [h.two v a] with u j _
    exact j
  exact ae_of_all _ (fun _ w => (a w).elim)

theorem FlatDensity.descend (h : FlatDensity μ b f) (m : Measurable (Function.uncurry f)) :
    ∀ᵐ u ∂μ.prod volume, Cylinder b u.2 → diskMean b f u.1 (u.2 2) = f u.1 u.2 := by
  filter_upwards [h.pairs m] with u j a
  have d : (fun v : Tangent => f u.1 (stack v (u.2 2))) =ᵐ[volume.restrict (ball 0 1)]
      fun _ => f u.1 u.2 := by
    have k := (measurePreserving_sub_right volume (lateral u.2)).quasiMeasurePreserving.ae j
    filter_upwards [ae_restrict_of_ae k,ae_restrict_mem measurableSet_ball] with v e hv
    have l : ‖v-lateral u.2‖ ≤ 2 := (norm_sub_le _ _).trans
      (by linarith [(mem_ball_zero_iff.mp hv),a.1])
    rw [← slide_stack]
    exact e l (cylinder_norm a)
  rw [diskMean,ite_eq_left a.2,average_congr d]
  exact setAverage_const (measure_ball_pos volume (0:Tangent) zero_lt_one).ne'
    measure_ball_lt_top.ne _

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

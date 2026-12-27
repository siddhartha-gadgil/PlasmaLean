/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnInterfaces

/-! # Weighted variation from two shifts in a small ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Metric
abbrev Y := ℝ × Space
local instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

/-- Translation in the normal and momentum variables, measured in weighted L¹. -/
def modulus (w f : Y → ℝ) (v : Y) := ∫ y, w y * |f (y+v) - f y|

/-- Local comparability allows a finite weighted integral even for unbounded weights. -/
structure Comparable (w f : Y → ℝ) (η C : ℝ) : Prop where
  mw : Measurable w
  mf : Measurable f
  nonneg : ∀ y, 0 ≤ w y
  finite : Integrable (fun y => w y * |f y|)
  scale : 0 < η
  factor : 0 ≤ C
  shift : ∀ y v, ‖v‖ ≤ η → w y ≤ C * w (y+v)

variable {w f : Y → ℝ} {η C : ℝ}

namespace Comparable
variable (h : Comparable w f η C)
include h

theorem positive (v : Y) : 0 ≤ modulus w f v :=
  integral_nonneg fun y => mul_nonneg (h.nonneg y) (abs_nonneg _)

private theorem difference {v : Y} (hv : ‖v‖ ≤ η) :
    Integrable (fun y => w y * |f (y+v) - f y|) ∧
    modulus w f v ≤ (C+1) * ∫ y, w y * |f y| := by
  have a := ((h.finite.comp_add_right v).const_mul C).add h.finite
  have b : ∀ y, w y * |f (y+v) - f y| ≤ C * (w (y+v) * |f (y+v)|) + w y * |f y| := by
    intro y
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (h.nonneg y)).trans ?_
    rw [mul_add,← mul_assoc]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (h.shift y v hv) (abs_nonneg _)) _
  have c : Integrable (fun y => w y * |f (y+v) - f y|) := by
    apply a.mono'
    · have := h.mf; have := h.mw; fun_prop
    exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (h.nonneg y) (abs_nonneg _))]
      exact b y
  have l := integral_mono c a b
  simp only [Pi.add_apply] at l
  rw [integral_add ((h.finite.comp_add_right v).const_mul C) h.finite,
    integral_const_mul,integral_add_right_eq_self (fun y => w y * |f y|)] at l
  exact ⟨c, by rw [add_mul,one_mul]; exact l⟩

theorem measurable : StronglyMeasurable (modulus w f) := by
  apply StronglyMeasurable.integral_prod_right
  have := h.mf
  have := h.mw
  unfold Function.uncurry
  simp only [← Real.norm_eq_abs]
  fun_prop

theorem local_integral : IntegrableOn (modulus w f) (ball 0 (3*η/4)) := by
  refine IntegrableOn.of_bound measure_ball_lt_top h.measurable.aestronglyMeasurable
    ((C+1) * ∫ y, w y * |f y|) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with v hv
  rw [Real.norm_of_nonneg (h.positive v)]
  rw [mem_ball_zero_iff] at hv
  exact (h.difference (v:=v) (by linarith [h.scale])).2

theorem split {u v : Y} (hu : ‖u‖ ≤ η) (hv : ‖v-u‖ ≤ η) (l : ‖v‖ ≤ η) :
    modulus w f v ≤ modulus w f u + C * modulus w f (v-u) := by
  unfold modulus
  rw [← integral_add_right_eq_self (fun y => w y * |f (y + (v-u)) - f y|) u,
    ← integral_const_mul, ← integral_add (h.difference hu).1
      (((h.difference hv).1.comp_add_right u).const_mul C)]
  refine integral_mono (h.difference l).1 ((h.difference hu).1.add
    (((h.difference hv).1.comp_add_right u).const_mul C)) ?_
  intro y
  simp only [add_assoc,add_sub_cancel]
  have a := abs_sub_le (f (y+v)) (f (y+u)) (f y)
  have b := mul_le_mul_of_nonneg_right (h.shift y u hu) (abs_nonneg (f (y+v) - f (y+u)))
  linarith [mul_le_mul_of_nonneg_left a (h.nonneg y)]

/-- An average of small shifts controls every shift of length at most η. -/
theorem two_shift {v : Y} (hv : ‖v‖ ≤ η) :
    modulus w f v ≤ (1+C) / volume.real (ball (0 : Y) (η/4)) *
      ∫ u in ball 0 (3*η/4), modulus w f u := by
  let B := ball (0 : Y) (3*η/4)
  let a := (1/2 : ℝ) • v
  let D := ball a (η/4)
  let F := B.indicator (modulus w f)
  have fi : Integrable F := h.local_integral.integrable_indicator measurableSet_ball
  have fp : ∀ y, 0 ≤ F y := indicator_nonneg (fun y _ => h.positive y)
  have fu : Integrable (fun y => F y + C * F (v-y)) :=
    fi.add ((fi.comp_sub_left v).const_mul C)
  have ha : ‖a‖ ≤ η/2 := by
    unfold a
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith
  have p := h.scale
  have l : ∫ _ in D, modulus w f v ≤ ∫ y in D, F y + C * F (v-y) := by
    refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      fu.integrableOn measurableSet_ball ?_
    intro y hy
    rw [show D = ball a (η/4) from rfl,mem_ball,dist_eq_norm] at hy
    have u : ‖y‖ < 3*η/4 := by linarith [norm_le_norm_sub_add y a]
    have j : ‖v-y‖ < 3*η/4 := by
      have id : v-y = a - (y-a) := by unfold a; module
      rw [id]
      linarith [norm_sub_le a (y-a)]
    rw [show F y = modulus w f y from indicator_of_mem (mem_ball_zero_iff.mpr u) _,
      show F (v-y) = modulus w f (v-y) from indicator_of_mem (mem_ball_zero_iff.mpr j) _]
    exact h.split (by linarith) (by linarith) hv
  replace l := l.trans (setIntegral_le_integral fu (Filter.Eventually.of_forall fun y =>
    add_nonneg (fp y) (mul_nonneg h.factor (fp _))))
  rw [setIntegral_const,smul_eq_mul,integral_add fi ((fi.comp_sub_left v).const_mul C),
    integral_const_mul,integral_sub_left_eq_self,← one_add_mul] at l
  have b : 0 < η/4 := by positivity
  have d : 0 < volume.real D := ENNReal.toReal_pos (measure_ball_pos volume a b).ne'
    measure_ball_lt_top.ne
  have eq : volume.real D = volume.real (ball (0:Y) (η/4)) := by
    unfold D
    rw [Measure.addHaar_real_ball _ _ b.le, Measure.addHaar_real_ball _ (0:Y) b.le]
  rw [← eq,div_mul_eq_mul_div,le_div_iff₀ d,mul_comm]
  unfold F B at l
  rwa [integral_indicator measurableSet_ball] at l

theorem integrable_kernel {K : Y → ℝ} (i : Integrable K)
    (off : ∀ y, η < ‖y‖ → K y = 0) :
    Integrable (fun y => K y * modulus w f y) := by
  let B := (C+1) * ∫ y, w y * |f y|
  refine (i.norm.mul_const B).mono' (i.aestronglyMeasurable.mul
    h.measurable.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
  rcases le_or_gt ‖y‖ η with l|l
  · rw [norm_mul,Real.norm_of_nonneg (h.positive y)]
    exact mul_le_mul_of_nonneg_left (h.difference l).2 (norm_nonneg _)
  · simp [off y l]

theorem kernel_bound {v : Y} (hv : ‖v‖ ≤ η) {K : Y → ℝ}
    (i : Integrable (fun y => K y * modulus w f y)) (nk : ∀ y, 0 ≤ K y)
    {κ : ℝ} (p : 0 < κ) (k : ∀ y ∈ ball (0:Y) (3*η/4), κ / η^4 ≤ K y) :
    modulus w f v ≤ ((1+C) * 4^4 / (volume.real (ball (0:Y) 1) * κ)) *
      ∫ u, K u * modulus w f u := by
  have b : 0 < volume.real (ball (0:Y) 1) := ENNReal.toReal_pos
    (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have q := h.scale
  have a := h.factor
  have j : κ / η^4 * (∫ u in ball 0 (3*η/4), modulus w f u) ≤
      ∫ u, K u * modulus w f u := by
    rw [← integral_const_mul]
    refine le_trans (setIntegral_mono_on (h.local_integral.const_mul _) i.integrableOn
      measurableSet_ball (fun y hy => mul_le_mul_of_nonneg_right (k y hy) (h.positive y)))
      (setIntegral_le_integral i (Filter.Eventually.of_forall (fun y =>
        mul_nonneg (nk y) (h.positive y))))
  refine (h.two_shift hv).trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left j (by positivity)))
  have dim : Module.finrank ℝ Y = 4 := by
    simp [Y,Space,Module.finrank_prod]
  rw [Measure.addHaar_real_ball _ _ (show 0 ≤ η/4 by positivity),dim]
  field_simp

end Comparable
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnVariation

/-! # Finite weighted mass and integrability of directional increments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Variation

variable {η ε L M : ℝ} {v : ℝ → ℝ} {F K : Y → ℝ}

/-- The enlarged momentum ball contains every base point of a nonzero
increment of length at most one. -/
def outer (L : ℝ) := |L| + 2

def cap (L : ℝ) (v : ℝ → ℝ) (p : Space) :=
  (ball (0 : Space) (outer L)).indicator (fun x => v ‖x‖) p

def major (L : ℝ) (v : ℝ → ℝ) (x : Y) := beta x.1 * cap L v x.2

def mass (L : ℝ) := (∫ z, beta z) *
  (surface * outer L + volume.real (ball (0:Space) (outer L)))

theorem outer_pos (L : ℝ) : 0 < outer L := by unfold outer; positivity

theorem mass_nonneg (L : ℝ) : 0 ≤ mass L :=
  mul_nonneg (integral_nonneg fun _ => (beta_pos _).le)
    (add_nonneg (mul_nonneg surface_nonneg (outer_pos _).le) measureReal_nonneg)

theorem Weight.major_nonneg (h : Weight ε v) (L : ℝ) (x : Y) : 0 ≤ major L v x :=
  mul_nonneg (beta_pos _).le (indicator_nonneg (fun _ _ => h.nonneg _) _)

theorem Weight.major_int (h : Weight ε v) (p : 0 < ε) (L : ℝ) :
    Integrable (major L v) := by
  have c : IntegrableOn (fun y : Space => v ‖y‖) (closedBall 0 (outer L)) :=
    ((h.cont p).comp continuous_norm).continuousOn.integrableOn_compact
    (isCompact_closedBall (0:Space) (outer L))
  exact beta_integrable.mul_prod
    ((c.mono_set ball_subset_closedBall).integrable_indicator measurableSet_ball)

theorem Weight.major_mass (h : Weight ε v) (p : 0 < ε) (L : ℝ) :
    (∫ x, major L v x) ≤ mass L := by
  rw [Measure.volume_eq_prod]
  unfold major mass cap
  rw [integral_prod_mul,integral_indicator measurableSet_ball]
  apply mul_le_mul_of_nonneg_left _ (integral_nonneg fun _ => (beta_pos _).le)
  rcases h with rfl|rfl
  · exact (weight_mass p (outer_pos _).le).trans (le_add_of_nonneg_right measureReal_nonneg)
  rw [setIntegral_const,smul_eq_mul,mul_one]
  exact le_add_of_nonneg_left (mul_nonneg surface_nonneg (outer_pos _).le)

theorem Slot.cost (f : Slot L M F) (h : Weight ε v) (y : Y) :
    base v y * |F y| ≤ major L v y * M := by
  by_cases d : y.2 ∈ ball (0:Space) (outer L)
  · rw [major,cap,indicator_of_mem d]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using f.bound y)
      (h.base_nonneg _)
  rw [mem_ball_zero_iff,not_lt] at d
  have z := f.off y (lt_of_lt_of_le (by unfold outer; linarith [le_abs_self L]) d)
  rw [z,abs_zero,mul_zero]
  exact mul_nonneg (h.major_nonneg _ _) f.nonneg

theorem Slot.increment_bound (f : Slot L M F) (h : Weight ε v) {s : Y} (d : ‖s‖ ≤ 1)
    (y : Y) : base v y * |F (y+s) - F y| ≤ major L v y * (M+M) := by
  by_cases a : y.2 ∈ ball (0:Space) (outer L)
  · rw [major,cap,indicator_of_mem a]
    apply mul_le_mul_of_nonneg_left _ (h.base_nonneg _)
    simpa only [Real.norm_eq_abs] using
      (norm_sub_le _ _).trans (add_le_add (f.bound (y+s)) (f.bound y))
  rw [mem_ball_zero_iff,not_lt] at a
  unfold outer at a
  have l : ‖s.2‖ ≤ 1 := (norm_snd_le _).trans d
  have b : ‖y.2‖ ≤ ‖(y+s).2‖ + ‖s.2‖ := by
    simpa only [Prod.snd_add,add_sub_cancel_right] using norm_sub_le (y.2+s.2) s.2
  rw [f.off y (by linarith [le_abs_self L]),f.off (y+s) (by linarith [le_abs_self L]),
    sub_zero,abs_zero,mul_zero]
  exact mul_nonneg (h.major_nonneg _ _) (add_nonneg f.nonneg f.nonneg)

theorem Slot.comparable (f : Slot L M F) (h : Weight ε v) (p : 0 < η)
    (q : η ≤ ε) (l : ε ≤ 1) : Comparable (base v) F η factor := by
  have u := p.trans_le q
  have m := (h.base_cont u).measurable
  refine ⟨m,f.meas,h.base_nonneg,?_,p,factor_pos.le,fun y s a => h.shift u l y s (a.trans q)⟩
  have a : Measurable (fun y => base v y * |F y|) :=
    m.mul (continuous_abs.measurable.comp f.meas)
  apply ((h.major_int u L).mul_const M).mono' a.aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_of_nonneg (mul_nonneg (h.base_nonneg _) (abs_nonneg _))]
  exact f.cost h y

end Variation
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change

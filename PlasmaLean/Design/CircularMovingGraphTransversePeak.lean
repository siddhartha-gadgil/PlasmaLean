/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphTransverseReduction

/-! # Weighted tangential averages of retarded fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Cone
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

namespace Box
variable (f : Box) {T : ℝ}

def peak (t : ℝ) := essSup (f.column t) volume

theorem peak_upper (t : ℝ) : ∀ᵐ z, f.column t z ≤ f.peak t :=
  ae_le_essSup (isBoundedUnder_of_eventually_le (ae_of_all _ (f.col_bdd t)))

theorem peak_min (t c : ℝ) (h : ∀ᵐ z, f.column t z ≤ c) : f.peak t ≤ c :=
  essSup_le_of_ae_le c h (IsBoundedUnder.isCoboundedUnder_le ⟨0,ae_of_all _ (f.col_pos t)⟩)

theorem peak_nonneg (t : ℝ) : 0 ≤ f.peak t := by
  obtain ⟨z,hz⟩ := (f.peak_upper t).exists
  exact (f.col_pos t z).trans hz

theorem peak_meas : Measurable f.peak := by
  apply measurable_of_Iic
  intro c
  have m := measurable_measure_prodMk_left (ν := (volume : Measure ℝ))
    (measurableSet_le f.col_meas (measurable_const (a := c))).compl
  have e : f.peak ⁻¹' Iic c =
      {s | (volume : Measure ℝ) {z | ¬ f.column s z ≤ c} = 0} := by
    ext s
    change f.peak s ≤ c ↔ volume {z | ¬ f.column s z ≤ c} = 0
    rw [← ae_iff]
    exact ⟨fun h => (f.peak_upper s).mono fun _ a => a.trans h,f.peak_min s c⟩
  rw [e]
  exact m (measurableSet_singleton 0)

theorem peak_integrable (T : ℝ) : IntegrableOn f.peak (Icc 0 T) := by
  refine (integrable_const ((∫ x, beta x)*f.bound)).mono' f.peak_meas.aestronglyMeasurable ?_
  filter_upwards with s
  rw [Real.norm_eq_abs,abs_of_nonneg (f.peak_nonneg _)]
  exact f.peak_min s _ (ae_of_all _ (f.col_bdd s))

theorem weighted_peak {b : ℝ → ℝ} (ib : IntegrableOn b (Icc 0 T)) :
    IntegrableOn (fun t => b t*f.peak t) (Icc 0 T) := by
  refine (ib.norm.mul_const ((∫ x, beta x)*f.bound)).mono'
    (ib.aestronglyMeasurable.mul f.peak_meas.aestronglyMeasurable) ?_
  filter_upwards with s
  rw [norm_mul,Real.norm_eq_abs (f.peak s),abs_of_nonneg (f.peak_nonneg _)]
  exact mul_le_mul_of_nonneg_left (f.peak_min s _ (ae_of_all _ (f.col_bdd s))) (norm_nonneg _)

/-- Vanishing beyond the causal wedge, up to negligible sets. -/
def Wedge (T : ℝ) := ∀ᵐ s ∂volume.restrict (Icc 0 T),
    ∀ᵐ z : ℝ, s < |z| → ∀ᵐ x, f.val s z x = 0

theorem wedge_bound (h : f.Wedge T) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T), Integrable (f.column s) ∧
      f.mass s ≤ ∫ z, (Icc (-T) T).indicator (fun _ => (∫ x, beta x)*f.bound) z := by
  let g := (Icc (-T) T).indicator (fun _ => (∫ x, beta x)*f.bound)
  have j : Integrable g := (integrable_indicator_iff measurableSet_Icc).mpr (integrable_const _)
  filter_upwards [ae_restrict_mem measurableSet_Icc,h] with s hs m
  have l : ∀ᵐ z, f.column s z ≤ g z := by
    filter_upwards [m] with z hz
    by_cases a : z ∈ Icc (-T) T
    · rw [show g z = _ from indicator_of_mem a _]
      exact f.col_bdd s z
    have big : s < |z| := hs.2.trans_lt (lt_of_not_ge (mt abs_le.mp a))
    have eq : f.column s z = 0 := integral_eq_zero_of_ae
      ((hz big).mono fun _ b => by dsimp; rw [b,mul_zero])
    rw [eq,show g z = 0 from indicator_of_notMem a _]
  have i : Integrable (f.column s) := j.mono'
    (f.col_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (l.mono fun z m => by
      change ‖f.column s z‖ ≤ _
      rwa [Real.norm_eq_abs,abs_of_nonneg (f.col_pos _ _)])
  exact ⟨i,integral_mono_ae i j l⟩

theorem mass_integrable (h : f.Wedge T) : IntegrableOn f.mass (Icc 0 T) := by
  have m : Measurable f.mass := f.col_meas.stronglyMeasurable.integral_prod_right'.measurable
  apply (integrable_const (∫ z, (Icc (-T) T).indicator
    (fun _ => (∫ x, beta x)*f.bound) z)).mono' m.aestronglyMeasurable
  filter_upwards [f.wedge_bound h] with s hs
  have p : 0 ≤ f.mass s := integral_nonneg (f.col_pos s)
  rw [Real.norm_eq_abs,abs_of_nonneg p]
  exact hs.2

end Box

end PlasmaLean.Circular.Construction.Flow.Persist.Cone

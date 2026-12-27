/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBulkIntegral

/-! # Bulk motion and centered energy in a protected volume -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Flights
open Set Fields MeasureTheory
open scoped ENNReal

/-- Squared speed of bulk motion weighted by the surviving number. -/
def bulk (β : ℝ) (a : Space → ℝ) : ℝ := ‖momentum β a‖^2 / number β a

/-- Kinetic energy in the local mean velocity frame, before unit normalization. -/
def centered (β : ℝ) (a : Space → ℝ) : ℝ := relativeEnergy β a (drift β a)

variable {p : Space → Space → ℝ} {β δ : ℝ} {D S : Set Space}

/-- Missing momentum is controlled by the two missing moments. The associated
bulk energy is quadratic in the fractional loss. -/
theorem MomentFloors.bulk_bound (h : MomentFloors β δ S p)
    (mp : Measurable (Function.uncurry p)) (bd : ∀ x v, p x v ∈ Icc (0:ℝ) 1)
    (pd : 0 < δ) (hd : δ < 1) {x : Space} (hx : x ∈ S) :
    let a := fun v => 1-p x v
    centered β a = rawEnergy β a - bulk β a ∧
    bulk β a ∈ Icc 0 (δ^2/(1-δ) * (velocityLaw β true).real univ) := by
  intro a
  have mf : Measurable (p x) := mp.comp (measurable_const.prodMk measurable_id)
  have fm := finite_moments (β := β) (fun en => (h.total en).1)
    (show Measurable a from measurable_const.sub mf)
    (fun v => ⟨sub_nonneg.mpr (bd x v).2,sub_le_self _ (bd x v).1⟩)
  have d := sub_pos.mpr hd
  have lo : (1-δ)*(velocityLaw β false).real univ < number β a :=
    (h.pointwise false x hx).2
  have pn := (mul_pos d (h.total false).2).trans lo
  refine ⟨fm.centered pn, div_nonneg (sq_nonneg _) pn.le, ?_⟩
  apply (div_le_iff₀ pn).mpr
  refine (h.squared_momentum mp bd pd hx).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left lo.le (by positivity))
  exact le_of_eq (by field_simp)

/-- Integrate the centered identity on any measurable protected volume.
The drift is removed locally before integrating in space. -/
theorem MomentFloors.bulk_integral (h : MomentFloors β δ S p)
    (mp : Measurable (Function.uncurry p)) (bd : ∀ x v, p x v ∈ Icc (0:ℝ) 1)
    (pd : 0 < δ) (hd : δ < 1) (sub : D ⊆ S) (md : MeasurableSet D) (fd : volume D ≠ ⊤) :
    let a := fun x v => 1-p x v
    (∫ x in D, centered β (a x)) =
      (∫ x in D, rawEnergy β (a x)) - (∫ x in D, bulk β (a x)) ∧
    (∫ x in D, bulk β (a x)) ∈ Icc 0
      (volume.real D * (δ^2/(1-δ) * (velocityLaw β true).real univ)) := by
  intro a
  have fin (en) : IsFiniteMeasure (velocityLaw β en) :=
    ⟨lt_top_iff_ne_top.mpr (h.total en).1⟩
  have ma : Measurable (Function.uncurry a) := measurable_const.sub mp
  have mn : StronglyMeasurable (fun x => number β (a x)) :=
    ma.stronglyMeasurable.integral_prod_right
  have mm : Measurable (fun z : Space × Space => a z.1 z.2 • z.2) := ma.smul measurable_snd
  have mv : StronglyMeasurable (fun x => momentum β (a x)) :=
    mm.stronglyMeasurable.integral_prod_right
  have mb : Measurable (fun x => bulk β (a x)) := (mv.measurable.norm.pow_const _).div mn.measurable
  have me : StronglyMeasurable (fun x => rawEnergy β (a x)) :=
    ma.stronglyMeasurable.integral_prod_right
  have ie : IntegrableOn (fun x => rawEnergy β (a x)) D := by
    refine (integrableOn_const (C := (velocityLaw β true).real univ) fd).mono'
      me.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have mx : Measurable (a x) := ma.comp (measurable_const.prodMk measurable_id)
    have b (v) : ‖a x v‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (bd x v).2)]
      exact sub_le_self _ (bd x v).1
    have i : Integrable (a x) (velocityLaw β true) :=
      (integrable_const (1:ℝ)).mono' mx.aestronglyMeasurable (ae_of_all _ b)
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [integral_const,smul_eq_mul,mul_one] using
      integral_mono i.norm (integrable_const (1:ℝ)) b
  let C := δ^2/(1-δ) * (velocityLaw β true).real univ
  have B (x) (hx : x ∈ D) := h.bulk_bound mp bd pd hd (sub hx)
  have ib : IntegrableOn (fun x => bulk β (a x)) D := by
    refine (integrableOn_const (C := C) fd).mono' mb.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem md] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (B x hx).2.1]
    exact (B x hx).2.2
  refine ⟨?_, setIntegral_nonneg md (fun x hx => (B x hx).2.1), ?_⟩
  · rw [← integral_sub ie ib]
    exact setIntegral_congr_fun md (fun x hx => (B x hx).1)
  · rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on ib (integrableOn_const fd) md (fun x hx => (B x hx).2.2)

end PlasmaLean.Circular.Construction.Flow.Persist.Flights

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelDaughterSection

/-! # Bounded compression of the physical emission law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

open Collision

/-- A joint compact bound for the centre momentum for either product and all directions. -/
def centreCap : Set Space :=
  (Prod.snd ∘ toCenter) '' closedBall (0 : Space × Space) 62000

/-- Its volume can be used as a finite factor in the density bound. -/
theorem centreCap_compact : IsCompact centreCap :=
  (isCompact_closedBall _ _).image (continuous_snd.comp smooth_toCenter.continuous)

/-- Changing to the two incoming centre variables expands the measure estimate
by at most a fixed finite constant. -/
theorem incoming_bound : ∃ J : ℝ, 0 ≤ J ∧
    ∀ a : Set (Space × Space), MeasurableSet a → a ⊆ closedBall 0 62000 →
    volume a ≤ ENNReal.ofReal J * volume (toLab ⁻¹' a) := by
  have r := (isCompact_closedBall (0 : Space × Space) 62000).image smooth_toCenter.continuous
  have c : Continuous (fun p => (fderiv ℝ toLab p).det) :=
    ContinuousLinearMap.continuous_det.comp (smooth_toLab.continuous_fderiv (by simp))
  obtain ⟨J,b⟩ := r.exists_bound_of_continuousOn c.continuousOn
  refine ⟨max J 0,le_max_right _ _,?_⟩
  intro a ma ha
  let : (volume : Measure (Space × Space)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have u := map_restrict_le_smul_restrict_of_leftInvOn
    (s := closedBall 0 62000) (f := toCenter) (t := univ) (g := toLab) volume
    smooth_toCenter.continuous.measurable.aemeasurable isOpen_univ
    (smooth_toLab.differentiable (by simp)).differentiableOn
    (mapsTo_univ _ _) (fun x _ => toLab_toCenter x)
    (fun x hx => (Real.norm_eq_abs _).ge.trans
      ((b _ ⟨x,hx,rfl⟩).trans (le_max_left J 0)))
  specialize u (toLab ⁻¹' a)
  have m := ma.preimage smooth_toLab.continuous.measurable
  rw [Measure.map_apply smooth_toCenter.continuous.measurable m,
    Measure.restrict_apply (m.preimage smooth_toCenter.continuous.measurable),
    Measure.restrict_univ,smul_apply,smul_eq_mul] at u
  refine le_trans (measure_mono ?_) u
  exact fun x hx => ⟨show toLab (toCenter x) ∈ a by rwa [toLab_toCenter],ha hx⟩

variable {out : Space × Space → Direction → Space}

/-- Integrate the uniform section estimate in the second centre variable. -/
theorem Channel.centre_bound (o : Channel out) (c : ℝ) (d : Direction)
    {s : Set Space} (ms : MeasurableSet s) :
    volume (toLab ⁻¹' {x | out x d ∈ s ∧ accepted c x ≠ 0}) ≤
      ((ENNReal.ofReal ((0.1985:ℝ)^3))⁻¹ * volume s) * volume centreCap := by
  have m : MeasurableSet {x | out x d ∈ s ∧ accepted c x ≠ 0} :=
    (ms.preimage (o.continuous.comp
      (continuous_id.prodMk continuous_const)).measurable).inter
      (isOpen_ne_fun (accepted_smooth c).continuous continuous_const).measurableSet
  rw [Measure.volume_eq_prod Space Space,
    Measure.prod_apply_symm (m.preimage smooth_toLab.continuous.measurable),
    ← setLIntegral_const,← lintegral_indicator centreCap_compact.measurableSet]
  refine lintegral_mono fun l => ?_
  by_cases hl : l ∈ centreCap
  · rw [indicator_of_mem hl]
    exact o.section_bound c l d ms
  · rw [indicator_of_notMem hl]
    apply le_of_eq
    refine measure_mono_null ?_ (measure_empty)
    intro P hp
    exfalso
    apply hl
    refine ⟨toLab (P,l),mem_closedBall_zero_iff.mpr (accepted_cap hp.2).le,?_⟩
    simp [toCenter_toLab]

/-- Only draws on which the accepted kernel is nonzero can contribute. -/
def active (c : ℝ) : Set Draw := {y | accepted c y.1 ≠ 0}

/-- The active set is measurable independently of the integration law. -/
theorem active_measurable (c : ℝ) : MeasurableSet (active c) :=
  (isOpen_ne_fun ((accepted_smooth c).continuous.comp continuous_fst)
    continuous_const).measurableSet

/-- Uniform compression of the unweighted active draw measure, including
cutoffs implemented by restricting either of the incident volume measures. -/
def Compression (out : Space × Space → Direction → Space) (C : ℝ) : Prop :=
  ∀ {μ ν : Measure Space}, μ ≤ volume → ν ≤ volume → ∀ c : ℝ,
    (((μ.prod ν).prod isotropic).restrict (active c)).map (Function.uncurry out) ≤
      ENNReal.ofReal C • volume

/-- The same constant applies to all angles, to both channels, and to every
momentum cutoff. The incoming change of coordinates is charged only once. -/
theorem compression : ∃ C : ℝ, 0 ≤ C ∧ ∀ out, Channel out → Compression out C := by
  obtain ⟨J,hJ,h⟩ := incoming_bound
  refine ⟨J * ((0.1985:ℝ)^3)⁻¹ * volume.real centreCap,
    mul_nonneg (by positivity) measureReal_nonneg,?_⟩
  intro out o μ ν hm hn c
  refine le_trans (Measure.map_mono (Measure.restrict_mono Subset.rfl
    (Measure.prod_mono (Measure.prod_mono hm hn) le_rfl)) o.continuous.measurable) ?_
  refine Measure.le_iff.mpr fun s ms => ?_
  have m := ms.preimage o.continuous.measurable
  rw [Measure.map_apply o.continuous.measurable ms,Measure.restrict_apply m,
    Measure.prod_apply_symm (m.inter (active_measurable c)),smul_apply,smul_eq_mul,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hJ,measureReal_def,
    ENNReal.ofReal_toReal centreCap_compact.measure_lt_top.ne,
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  refine le_trans (lintegral_mono (g := fun _ : Direction =>
    ENNReal.ofReal J * ((ENNReal.ofReal ((0.1985:ℝ)^3))⁻¹ * volume s * volume centreCap))
    ?_) ?_
  · intro d
    have u : MeasurableSet {x | out x d ∈ s ∧ accepted c x ≠ 0} :=
      (m.inter (active_measurable c)).preimage (measurable_id.prodMk measurable_const)
    exact (h _ u fun _ hx => mem_closedBall_zero_iff.mpr (accepted_cap hx.2).le).trans
      (mul_le_mul_right (o.centre_bound c d ms) _)
  · rw [lintegral_const,measure_univ,mul_one]
    simp only [mul_assoc,mul_comm (volume s) (volume centreCap),le_refl]

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

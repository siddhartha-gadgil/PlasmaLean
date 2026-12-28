/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakTranslate

/-! # Restricting translation errors to a causal observation ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Timelike

open Tail

variable {m q : Fin 6 → ℝ} {b : Symbol} {c : Profile}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field} {T t s A C L S X U J : ℝ}
    {K : Space → ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u : History T}
    {F : Space × ℝ → ℝ} {f : ℝ → Total} {g : Total} {y : Space}
    {rate : Fin 6 → ℝ → ℝ}

variable {τ β R₀ : ℝ} {V : Atlas} {Z : ℝ × Space → ℝ} {x z : Space}
    {v : ℝ≥0} {γ : ℝ → Space}

open scoped Classical

def wrap (Z : ℝ × Space → ℝ) (x : Space) (τ X : ℝ) (z : Space × ℝ) :=
  if z.1 ∈ ball x (2*τ+3) then min X (Z (z.2,z.1-x)) else X

theorem wrap_control (m : Measurable Z) (p : ∀ z, 0 ≤ Z z) (q : 0 ≤ X) (x : Space) (τ : ℝ) :
    Control (wrap Z x τ X) X := by
  refine ⟨Measurable.ite (measurableSet_ball.preimage measurable_fst)
    (measurable_const.min (m.comp (show Measurable (fun z : Space × ℝ => (z.2,z.1-x)) by fun_prop)))
      measurable_const,?_⟩
  intro z
  unfold wrap
  split
  · exact ⟨le_min q (p _),min_le_left _ _⟩
  exact ⟨q,le_rfl⟩

theorem wrap_bulk (i : Integrable Z) (m : Measurable Z) (p : ∀ z, 0 ≤ Z z)
    (q : 0 ≤ X) (x : Space) (τ : ℝ) :
    bulk (wrap Z x τ X) x τ ≤ ∫ z, Z z := by
  let G (z : ℝ × Space) := Z (z.1,z.2-x)
  let J := Ioc (0:ℝ) τ ×ˢ ball x (2*τ+3)
  have : (volume : Measure (ℝ × Space)).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have e : G = fun z => Z (z-(0,x)) := by
    ext ⟨u,w⟩
    simp [G]
  have j : Integrable G := by rw [e]; exact i.comp_sub_right _
  have a : (∫ z, G z) = ∫ z, Z z := by rw [e]; exact integral_sub_right_eq_self Z _
  have u : IsFiniteMeasure ((volume : Measure (ℝ × Space)).restrict J) := by
    rw [Measure.volume_eq_prod]
    unfold J
    rw [← Measure.prod_restrict]
    have : IsFiniteMeasure (volume.restrict (ball x (2*τ+3))) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    infer_instance
  have d := wrap_control m p q x τ
  have k : IntegrableOn (fun z : ℝ × Space => wrap Z x τ X z.swap) J := by
    apply Integrable.of_bound (d.meas.comp measurable_swap).aestronglyMeasurable X
    filter_upwards with z
    rw [Function.comp_apply,Real.norm_of_nonneg (d.bound _).1]
    exact (d.bound _).2
  have v : (∫ z in J, wrap Z x τ X z.swap) ≤ ∫ z, G z := by
    apply le_trans _ (setIntegral_le_integral (s:=J) j (ae_of_all _ fun _ => p _))
    apply integral_mono_ae k j.integrableOn
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_ball)] with z h
    change wrap Z x τ X (z.2,z.1) ≤ _
    simp only [wrap, h.2, ↓reduceIte]
    exact min_le_right _ _
  rw [a] at v
  unfold J at k v
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at k
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod_symm _ k] at v
  exact v

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

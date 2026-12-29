/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragConversion

/-! # Joint age and mark integration of two drag channels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

namespace Drag

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {t τ y c : ℝ} {g E F : X → ℝ → ℝ} {e : X → ℝ}

/-- A joint mark/age detector. -/
structure Detector (τ c t : ℝ) (e : X → ℝ) (E : X → ℝ → ℝ) : Prop where
  joint : Measurable (Function.uncurry E)
  accurate : ∀ᵐ x ∂μ, Resolution τ c (e x) t (E x)

theorem count_measurable (m : Measurable (Function.uncurry g))
    (n : Measurable (Function.uncurry E)) :
    Measurable (fun x => count t y (E x) (g x)) := by
  have f := m.indicator (measurableSet_lt (measurable_const (a:=y)) n)
  exact (f.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ico 0 t))).measurable

theorem count_abs_le {v : ℝ} {G Z : ℝ → ℝ} (j : History G t) (m : Measurable Z)
    (h : ∀ u ∈ Ico 0 t, G u ≤ v) :
    ‖count t y Z G‖ ≤ volume.real (Ico 0 t)*v := by
  rw [Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ count t y Z G from setIntegral_nonneg measurableSet_Ico
      fun _ p => j.nn y Z p),← smul_eq_mul,← setIntegral_const]
  apply setIntegral_mono_on (j.finite_channel m)
    (integrableOn_const measure_Ico_lt_top.ne) measurableSet_Ico
  intro u p
  rcases lt_or_ge y (Z u) with k|k
  · rw [channel_inside k]
    exact h u p
  rw [channel_outside k]
  exact (j.pos u p).le.trans (h u p)

structure Profiles (μ : Measure X) (t b : ℝ) (g : X → ℝ → ℝ) : Prop where
  joint : Measurable (Function.uncurry g)
  valid : ∀ᵐ x ∂μ, History (g x) t ∧ (∀ u ∈ Ico 0 t, g x u ≤ b)

variable {b : ℝ}

theorem Profiles.finite (r : Profiles μ t b g) (p : Detector (μ:=μ) τ c t e E) :
    Integrable (fun x => count t y (E x) (g x)) μ := by
  apply Integrable.of_bound (count_measurable r.joint p.joint).aestronglyMeasurable
    (volume.real (Ico 0 t) * b)
  filter_upwards [r.valid,p.accurate] with x h k
  exact count_abs_le h.1 k.measurable h.2

theorem mixture (r : Profiles μ t b g) (j : 0 < μ univ) (p : 0 < τ)
    (q : c ∈ Icc 300 700) (s : 1.10 * τ ≤ t) (u : ∀ᵐ x ∂μ, e x ∈ Ioo 1700 6100)
    (hi : Detector (μ:=μ) τ c t e E) (lo : Detector (μ:=μ) τ c t e F) :
    Gap (∫ x, count t 350 (F x) (g x) ∂μ) (∫ x, count t 1500 (E x) (g x) ∂μ) := by
  apply aggregate j (r.finite lo) (r.finite hi)
  filter_upwards [r.valid,u,hi.accurate,lo.accurate] with x h a k m
  obtain ⟨v,w⟩ := fixed_mark p q a s h.1 k m
  exact ⟨v,w⟩

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

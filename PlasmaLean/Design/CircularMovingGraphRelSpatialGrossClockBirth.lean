/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockFlat

/-! # Birthplaces of cohorts defined by arbitrary measurable time sets -/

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
open scoped ContDiff ENNReal

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


variable {frac : ℝ} {T : Set ℝ}

theorem Uniform.live (h : Uniform A ρ) (ht : t ∈ I) (e : A ⊆ D)
    (d : Regular D) (u : Thin A frac) (m : MeasurableSet T) :
    Clock.live D ρ t (T ×ˢ risk A) ≤ ENNReal.ofReal frac * Clock.live D ρ t (T ×ˢ A) := by
  have k : Measurable (fun x : Space => (t,x)) := by fun_prop
  rw [Clock.live,Measure.map_apply k (m.prod (risk_measurable u.meas)),
    Measure.map_apply k (m.prod u.meas)]
  by_cases a : t ∈ T
  · simpa [a] using h.stock ht e d u
  simp [a]

theorem Rates.packet (r : Rates D M S) (m : MeasurableSet T) (e : A ⊆ D)
    (u : MeasurableSet A) : Clock.packet D S 0 10 (T ×ˢ A) =
      ∫⁻ t in T ∩ Ioc (0:ℝ) 10, ∫⁻ x in A, ENNReal.ofReal (S t x) := by
  rw [Clock.packet,withDensity_apply _ (m.prod u),slab,Measure.prod_restrict,
    Measure.restrict_restrict (m.prod u),prod_inter_prod,inter_eq_self_of_subset_left e,
    ← Measure.prod_restrict]
  exact lintegral_prod _ (r.meas.ennreal_ofReal.aemeasurable)

theorem Uniform.packet (h : Uniform A S) (r : Rates D M S) (e : A ⊆ D)
    (u : Thin A frac) (m : MeasurableSet T) :
    Clock.packet D S 0 10 (T ×ˢ risk A) ≤
      ENNReal.ofReal frac * Clock.packet D S 0 10 (T ×ˢ A) := by
  rw [r.packet m (show risk A ⊆ D from inter_subset_left.trans e) (risk_measurable u.meas),
    r.packet m e u.meas,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (m.inter measurableSet_Ioc)] with t ht
  exact h.thin (Ioc_subset_Icc_self ht.2) e r.reg u

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


theorem SpatialLaw.rectangle (h : SpatialLaw D ρ S μ B E X)
    (m : MeasurableSet T) (u : MeasurableSet A) :
    μ {y | B y ∈ T ∧ X y (B y) ∈ A} = live D ρ 0 (T ×ˢ A) + packet D S 0 10 (T ×ˢ A) := by
  have l : Measurable (fun y => (B y,X y (B y))) :=
    h.birth.prodMk (h.joint.comp (h.birth.prodMk measurable_id))
  rw [← add_apply,← h.starts,Measure.map_apply l (m.prod u)]
  rfl

theorem SpatialLaw.origins (h : SpatialLaw D ρ S μ B E X)
    (f : Uniform A ρ) (s : Uniform A S) (e : A ⊆ D) (u : Thin A frac) (m : MeasurableSet T) :
    μ {y | B y ∈ T ∧ X y (B y) ∈ risk A} ≤
      ENNReal.ofReal frac * μ {y | B y ∈ T ∧ X y (B y) ∈ A} := by
  obtain ⟨_,_,_,_,_,w,c⟩ := h.accepted
  rw [h.rectangle m (risk_measurable u.meas),h.rectangle m u.meas,mul_add]
  exact add_le_add (f.live launch.property e w.reg u m) (s.packet (w.rates c) e u m)

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

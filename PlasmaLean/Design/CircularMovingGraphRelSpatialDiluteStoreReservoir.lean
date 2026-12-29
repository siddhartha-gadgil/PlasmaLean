/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteStoreTotal

/-! # A passive reservoir for the entire physical pulse -/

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


namespace Store
open Distributed
open scoped Interval
variable {D : Set Space} {B k C Δ t : ℝ} {q : ℝ → Space → ℝ}

/-- Heat storage at the power deposition sites. Temperature is in kelvin.
The equation describes ideal local interception without conduction. -/
structure Reservoir (T : ℝ) (D : Set Space) (q : ℝ → Space → ℝ)
    (C Δ : ℝ) (θ : ℝ → Space → ℝ) : Prop where
  compact : IsCompact D
  positive : 0 < C
  finite : Integrable (Distributed.capacity D C)
  source : ∀ t ∈ Icc (0:ℝ) T, ∀ᵐ x, x ∉ D → q t x = 0
  initial : ∀ x, θ 0 x = 300
  outside : ∀ t x, x ∉ D → θ t x = 300
  safe : ∀ t ∈ Icc (0:ℝ) T, ∀ x, θ t x ∈ Ico 300 (300+Δ)
  increasing : ∀ x, MonotoneOn (fun t => θ t x) (Icc 0 T)
  local_law : ∀ x, AbsolutelyContinuousOnInterval (fun t => θ t x) 0 T ∧
    ∀ᵐ s ∂volume.restrict (Icc (0:ℝ) T),
      HasDerivAt (fun t => θ t x) (intake D q s x / C) s ∧
      Distributed.capacity D C x * deriv (fun t => θ t x) s = intake D q s x
  balance : ∀ t x, Distributed.excess D C θ t x = Distributed.gain D q t x
  every : ∀ᵐ x, ∀ t ∈ Icc (0:ℝ) T, Distributed.excess D C θ t x = ∫ r in (0:ℝ)..t, q r x
  total : ∀ t ∈ Icc (0:ℝ) T, Integrable (Distributed.excess D C θ t) ∧
    (∫ z, Distributed.excess D C θ t z) = (∫ r in (0:ℝ)..t, ∫ z, q r z) ∧
    (∫ z, Distributed.excess D C θ t z) ∈ Icc 0 (volume.real D * C * Δ)

theorem reservoir (p : 0 < k) (h : Source D B q)
    (m : Distributed.Passive D q C Δ (Distributed.temperature D q C)) :
    let P := region k D
    let w := channel k (k⁻¹^2) q
    Reservoir (k*10) P w (C/k) Δ (Distributed.temperature P w (C/k)) := by
  have u := compact p h.compact
  have d := div_pos m.positive p
  refine ⟨u,d,(integrable_indicator_iff u.measurableSet).mpr
    (integrableOn_const u.measure_lt_top.ne),fun _ ht => isolated p h ht,?_,?_,?_,?_,?_,
    stored_eq d,?_,?_⟩
  · intro x
    rw [temperature_eq p,zero_div,m.initial]
  · intro t x hx
    rw [temperature_eq p]
    exact m.outside _ _ hx
  · intro t ht x
    rw [temperature_eq p]
    exact m.safe _ (clock_time p ht) _
  · intro x s hs t ht st
    simp only [temperature_eq p]
    exact m.increasing _ (clock_time p hs) (clock_time p ht) (div_le_div_of_nonneg_right st p.le)
  · intro x
    exact local_ode (by positivity) d x (time h _ _ _ _)
  · filter_upwards [all_times p h] with x hx t ht
    exact (stored_eq d t x).trans (hx t ht)
  intro t ht
  rw [funext (stored_eq (D := region k D) (q := channel k (k⁻¹^2) q) d t)]
  have j := energy_total p h ht
  refine ⟨j.1,j.2,?_⟩
  rw [gain_total p,size p h.compact.measurableSet]
  have s := (m.total h (clock_time p ht)).2.2
  rw [funext (m.balance (t/k))] at s
  exact ⟨mul_nonneg (sq_nonneg _) s.1,
    (mul_le_mul_of_nonneg_left s.2 (sq_nonneg _)).trans_eq (by field_simp)⟩

end Store

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

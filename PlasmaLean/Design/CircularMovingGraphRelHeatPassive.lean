/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelHeatIntegral

/-! # A finite passive reservoir at every deposition point -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval

open Pulse PhaseData Spatial Cuts
open PlasmaLean.Contract

namespace Distributed

variable {D : Set Space} {B s t : ℝ} {q : ℝ → Space → ℝ}

/-- Volumetric heat capacity in joules per cubic metre per kelvin. No
capacity is placed outside the prescribed capture region. -/
def capacity (D : Set Space) (C : ℝ) := D.indicator (fun _ => C)

/-- Excess energy density over the 300 K initial state. -/
def excess (D : Set Space) (C : ℝ) (θ : ℝ → Space → ℝ) (t : ℝ) (x : Space) :=
  capacity D C x * (θ t x - 300)

/-- Ideal isolated storage with a temperature ceiling. There is no internal
heat conduction, leakage or feedback on the kinetic source. A distribution
actually intercepting the power is an assumption of this auxiliary model. -/
structure Passive (D : Set Space) (q : ℝ → Space → ℝ) (C Δ : ℝ)
    (θ : ℝ → Space → ℝ) : Prop where
  positive : 0 < C
  finite : Integrable (capacity D C)
  initial : ∀ x, θ 0 x = 300
  outside : ∀ t x, x ∉ D → θ t x = 300
  safe : ∀ t ∈ Icc (0:ℝ) 10, ∀ x, θ t x ∈ Ico 300 (300+Δ)
  increasing : ∀ x, MonotoneOn (fun t => θ t x) (Icc 0 10)
  balance : ∀ t x, excess D C θ t x = gain D q t x

/-- The explicit response to local passive capture, in kelvin. -/
def temperature (D : Set Space) (q : ℝ → Space → ℝ) (C : ℝ) (t : ℝ) (x : Space) :=
  300 + gain D q t x / C

/-- A pure local integral has no stored energy outside the deposition region. -/
theorem gain_off {x : Space} (n : x ∉ D) : gain D q t x = 0 := by
  simp [gain,intake,indicator_of_notMem n]

/-- A ten-second dose below the prescribed heat capacity times the
temperature margin suffices, independently of spatial concentration. -/
theorem Source.passive (h : Source D B q) {C Δ : ℝ} (p : 0 < C) (reserve : 10*B < Δ*C) :
    Passive D q C Δ (temperature D q C) := by
  refine ⟨p,(integrable_indicator_iff h.compact.measurableSet).mpr
    (integrableOn_const h.compact.measure_lt_top.ne),?_,?_,?_,?_,?_⟩
  · intro x
    simp [temperature,gain]
  · intro t x n
    simp [temperature,gain_off n]
  · intro t ht x
    have a := h.gain_bound ht x
    exact ⟨le_add_of_nonneg_right (div_nonneg a.1 p.le),
      add_lt_add_right ((div_lt_iff₀ p).mpr (a.2.trans_lt reserve)) _⟩
  · intro x s _ t _ st
    have e := h.local_balance x s t
    have b : gain D q s x ≤ gain D q t x :=
      (le_add_of_nonneg_right (intervalIntegral.integral_nonneg st
        (fun r _ => (h.intake_bound r x).1))).trans_eq e
    exact add_le_add_right (div_le_div_of_nonneg_right b p.le) _
  intro t x
  by_cases a : x ∈ D
  · rw [excess,capacity,indicator_of_mem a,temperature,add_sub_cancel_left,
      mul_div_cancel₀ _ p.ne']
  rw [excess,capacity,indicator_of_notMem a,zero_mul,gain_off a]

/-- The physical source is integrated for almost every location, with the
same exceptional set for the entire pulse. -/
theorem Passive.all_prefixes {C Δ : ℝ} {θ : ℝ → Space → ℝ} (a : Passive D q C Δ θ)
    (h : Source D B q) :
    ∀ᵐ x, ∀ t ∈ Icc (0:ℝ) 10, excess D C θ t x = ∫ r in (0:ℝ)..t, q r x := by
  filter_upwards [h.all_prefixes] with x j t ht
  exact (a.balance t x).trans (j t ht)

end Distributed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

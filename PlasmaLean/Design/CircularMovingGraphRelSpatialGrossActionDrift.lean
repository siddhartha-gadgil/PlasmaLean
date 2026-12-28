/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionDirection

/-! # Controlling a frozen spatial test in the presence of action -/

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

namespace Gross.Action
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


variable (e : Data D W A M ρ S J)
variable {f : ℝ × Space → ℝ} {F : Fee}

def taxed (D : Set Space) (ρ : ℝ → Space → ℝ) (J : ℝ → Space → Space) (S : ℝ → Space → ℝ)
    (f : ℝ × Space → ℝ) (F : Fee) (t : ℝ) := Clock.value D f S t - feeRate D ρ J F t

include e

theorem Data.fee_drift (c : ContDiff ℝ ∞ f) (q : Directional F f)
    (hs : s ∈ I) (ht : t ∈ I) (st : s < t)
    {δ : ℝ} (close : ∀ u ∈ Icc s t, ∀ x ∈ D, ‖Cone.slice f u x - Cone.slice f s x‖ ≤ δ)
    (near : ∀ u ∈ Icc s t, |Clock.value D (fixed (Cone.slice (Cone.clock f) s)) ρ u -
      Clock.value D (fixed (Cone.slice (Cone.clock f) s)) ρ s| < δ) :
    (∫ u in s..t, taxed D ρ J S f F u) - (t-s)*(Clock.value D (fixed (Cone.slice (Cone.clock f) s)) ρ s + δ +
      volume.real D*(δ*M)) ≤ Clock.value D (fixed (Cone.slice f s)) ρ t - Clock.value D f ρ s := by
  have A : IntervalIntegrable (taxed D ρ J S f F) volume s t :=
    (e.source c.continuous hs ht st.le).sub (e.fee_int F hs ht)
  have B := e.source (f:=fixed (Cone.slice f s))
    ((Cone.smooth c s).continuous.comp continuous_snd) hs ht st.le
  obtain ⟨E,w⟩ := e.weak (Cone.smooth c s) hs ht
  change _ ≤ Clock.value D (fixed (Cone.slice f s)) ρ t - Clock.value D (fixed (Cone.slice f s)) ρ s
  rw [w,← intervalIntegral.integral_add B E,← smul_eq_mul,← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub A intervalIntegrable_const]
  apply intervalIntegral.integral_mono_on st.le (A.sub intervalIntegrable_const) (B.add E)
  intro u hu
  have hu' := Icc_subset_Icc hs.1 ht.2 hu
  have m : Measurable (S u) := e.law.measurable.comp (measurable_const.prodMk measurable_id)
  have z := Current.error e.region.reg (Cone.smooth c u).continuous (Cone.smooth c s).continuous m
    (ae_restrict_of_ae_restrict_of_subset e.region.sub (e.law.source u hu')) (close _ hu)
  rw [Real.norm_eq_abs,abs_le] at z
  have l := e.lower c q hs hu'
  unfold taxed
  change Clock.value D (fixed (Cone.slice f u)) S u - _ - _ ≤ _
  linarith only [z.2,l,(abs_lt.mp (near u hu)).2]

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

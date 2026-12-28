/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossConeIncrement

/-! # One-sided estimate for a moving causal probe -/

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

namespace Gross.Cone
open scoped Interval

variable {D W : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g k : Space → ℝ} {f : ℝ × Space → ℝ}


theorem drift (d : Regular D) (sub : D ⊆ W) (h : Channel W M ρ S J)
    (q : Probe D a b f) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (ha : a ∈ I) (hb : b ∈ I) (st : s < t)
    {δ : ℝ} (close : ∀ u ∈ Icc s t, ∀ x ∈ D, ‖slice f u x - slice f s x‖ ≤ δ)
    (near : ∀ u ∈ Icc s t, |testMass (slice (clock f) s) ρ u -
      testMass (slice (clock f) s) ρ s| < δ) :
    (∫ u in s..t, tested f S u) - (t-s)*(testMass (slice (clock f) s) ρ s + δ +
      volume.real D*(δ*M)) ≤ testMass (slice f s) ρ t - testMass (slice f s) ρ s := by
  have i := Icc_subset_Icc ha.1 hb.2
  have j := Icc_subset_Icc hs.1 ht.2
  have A := source_int d sub h.toBalance q.regular.continuous (fun z hz => q.inside z (j hz))
    (i hs) (i ht) st.le
  have B : IntervalIntegrable (testMass (slice f s) S) volume s t :=
    source_int (f:=fun z => f (s,z.2)) d sub h.toBalance
      (q.regular.continuous.comp (continuous_const.prodMk continuous_snd))
      (fun _ _ => q.inside s hs) (i hs) (i ht) st.le
  have cs := smooth q.regular s
  obtain ⟨cf,w⟩ := h.weak _ cs (compact d (q.inside _ hs)) ((q.inside _ hs).trans sub)
  have E := cf.mono_set ((uIcc_subset_Icc (i hs) (i ht)).trans Icc_subset_uIcc)
  rw [w s (i hs) t (i ht),← intervalIntegral.integral_add B E,
    ← smul_eq_mul,← intervalIntegral.integral_const,← intervalIntegral.integral_sub A
      intervalIntegrable_const]
  apply intervalIntegral.integral_mono_on st.le (A.sub intervalIntegrable_const) (B.add E)
  intro u hu
  have hu' := i (j hu)
  have m : Measurable (S u) := h.measurable.comp (measurable_const.prodMk measurable_id)
  have z := test_error d (smooth q.regular u).continuous cs.continuous (q.inside _ (j hu))
    (q.inside _ hs) m (ae_restrict_of_ae_restrict_of_subset sub (h.source u hu')) (close _ hu)
  rw [Real.norm_eq_abs,abs_le] at z
  have l := flux_lower d sub h q hs hu'
  change tested f S u - _ ≤ testMass (slice f s) S u + testFlux (slice f s) J u
  unfold tested
  linarith only [z.2,l,(abs_lt.mp (near u hu)).2]

end Gross.Cone

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

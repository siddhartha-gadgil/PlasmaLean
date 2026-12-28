/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockWeight

/-! # A conservative observation window with local production -/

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


theorem masked_bound (d : Regular D) {ρ : ℝ → Space → ℝ} (p : 0 ≤ M)
    (b : ∀ᵐ x ∂volume.restrict D, ‖ρ t x‖ ≤ M) :
    ∀ᵐ x ∂volume.restrict (univ : Set Space), ‖masked D ρ t x‖ ≤ M := by
  rw [Measure.restrict_univ]
  filter_upwards [(ae_restrict_iff' d.op.measurableSet).mp b] with x h
  by_cases k : x ∈ D
  · simpa only [masked,indicator_of_mem k] using h k
  simpa only [masked,indicator_of_notMem k,norm_zero] using p

theorem Window.global (w : Window D W A J) (h : Channel W M ρ S J) :
    Channel univ M (masked D ρ) (masked D S) J := by
  obtain ⟨χ,k⟩ := w.cutoff
  have e (t) (ht : t ∈ I) := ae_restrict_of_ae_restrict_of_subset w.sub (h.density t ht).2
  have z := w.reg.op.measurableSet
  refine ⟨⟨h.duration,h.pos,?_,h.current,fun t ht => ⟨(h.density _ ht).1.indicator z,
    masked_bound w.reg h.pos (e t ht)⟩,fun t ht => masked_bound w.reg h.pos
      (ae_restrict_of_ae_restrict_of_subset w.sub (h.source _ ht)),?_,?_⟩,?_⟩
  · exact h.measurable.indicator (z.preimage measurable_snd)
  · intro t ht
    rw [Measure.restrict_univ]
    filter_upwards [(ae_restrict_iff' z).mp
      (ae_restrict_of_ae_restrict_of_subset w.sub (h.flux _ ht)),w.off t ht] with x l m
    by_cases j : x ∈ D
    · exact l j
    rw [m (fun hx => j (w.interior hx)),norm_zero]
    exact h.pos
  · intro g c _ _
    have a (n) := h.weak (fun x => χ n x * g x) ((k.smooth n).mul c)
      (Gross.Cone.compact w.reg (tsupport_mul_subset_left.trans (k.support n)))
      ((tsupport_mul_subset_left.trans (k.support n)).trans w.sub)
    have eq (n) : EqOn (testFlux (fun x => χ n x * g x) J) (testFlux g J) I :=
      fun _ ht => w.test k n _ ht
    constructor
    · apply (a 0).1.congr
      intro t ht
      apply eq 0
      simpa only [uIcc_of_le (show (0:ℝ) ≤ 10 by norm_num)] using uIoc_subset_uIcc ht
    intro s hs t ht
    refine tendsto_nhds_unique ((k.limit w.reg (h.density _ ht).1 (e t ht) c.continuous).sub
      (k.limit w.reg (h.density _ hs).1 (e s hs) c.continuous)) ?_
    apply ((k.source w.reg w.sub h.toBalance c.continuous hs ht).add_const _).congr'
    filter_upwards with n
    rw [(a n).2 s hs t ht,intervalIntegral.integral_congr (f:=testFlux (fun x => χ n x * g x) J)
      (g:=testFlux g J) (fun _ hi => eq n (uIcc_subset_Icc hs ht hi))]
  intro t ht
  rw [Measure.restrict_univ]
  filter_upwards [(ae_restrict_iff' z).mp
    (ae_restrict_of_ae_restrict_of_subset w.sub (h.speed _ ht)),w.off t ht] with x l m
  by_cases j : x ∈ D
  · simpa only [masked,indicator_of_mem j] using l j
  rw [m (fun hx => j (w.interior hx)),masked,indicator_of_notMem j,norm_zero,mul_zero]

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

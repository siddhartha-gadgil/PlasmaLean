/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossConeStable

/-! # Continuity of time-dependent weighted inventories -/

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


theorem control (D : Set Space) (M : ℝ) {ε : ℝ} (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * (volume.real D * (δ*M)) + 2 * δ < ε := by
  have h : Continuous (fun y : ℝ => 2 * (volume.real D * (y*M)) + 2*y) := by fun_prop
  have a : 2 * (volume.real D * (0*M)) + 2*0 < ε := by simpa
  have b : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  exact (b.and ((h.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually (gt_mem_nhds a))).exists

theorem tested_continuous (d : Regular D) (sub : D ⊆ W) (h : Balance W 10 M ρ S J)
    (c : ContDiff ℝ ∞ f) (sup : ∀ t ∈ Icc a b, tsupport (slice f t) ⊆ D)
    (ha : a ∈ I) (hb : b ∈ I) : ContinuousOn (tested f ρ) (Icc a b) := by
  intro t ht
  have i := Icc_subset_Icc ha.1 hb.2
  have j := static_continuous d sub h (smooth c t) (sup _ ht)
  rw [Metric.continuousWithinAt_iff]
  intro ε e
  obtain ⟨η,p,small⟩ := control D M e
  obtain ⟨δ,q,close⟩ := uniformly d c.continuous p
  obtain ⟨δ',q',test⟩ := Metric.continuousWithinAt_iff.mp (j _ (i ht)) η p
  refine ⟨min δ δ',lt_min q q',?_⟩
  intro u hu m
  have z := h.density u (i hu)
  have k := test_error d (smooth c u).continuous (smooth c t).continuous (sup _ hu) (sup _ ht)
    z.1 (ae_restrict_of_ae_restrict_of_subset sub z.2) (close u (i hu) t (i ht)
      (lt_of_lt_of_le m (min_le_left _ _)))
  have l := test (i hu) (lt_of_lt_of_le m (min_le_right _ _))
  rw [← dist_eq_norm] at k
  apply (dist_triangle _ (testMass (slice f t) ρ u) _).trans_lt
  unfold tested
  exact lt_of_le_of_lt (add_le_add k l.le) (by linarith)

end Gross.Cone

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossConeSlice

/-! # Temporal continuity supplied by weak balance -/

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


theorem source_int (d : Regular D) (sub : D ⊆ W) (h : Balance W 10 M ρ S J)
    (c : Continuous f) (sup : ∀ t ∈ Icc a b, tsupport (slice f t) ⊆ D)
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    IntervalIntegrable (tested f S) volume a b := by
  have m : StronglyMeasurable (tested f S) :=
    StronglyMeasurable.integral_prod_right (c.measurable.mul h.measurable).stronglyMeasurable
  obtain ⟨K,k⟩ := (isCompact_Icc.prod d.bd.isCompact_closure).exists_bound_of_continuousOn
    (c.continuousOn (s:=Icc a b ×ˢ closure D))
  rw [intervalIntegrable_iff,uIoc_of_le hab]
  refine IntegrableOn.of_bound measure_Ioc_lt_top m.aestronglyMeasurable (volume.real D * (K*M)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have j := Ioc_subset_Icc_self hu
  have e := Icc_subset_Icc ha.1 hb.2 j
  rw [tested,restrict_test (sup _ j),← smul_eq_mul,← setIntegral_const]
  apply norm_integral_le_of_norm_le
    (integrableOn_const (C:=K*M) (d.bd.measure_lt_top (μ:=volume)).ne)
  filter_upwards [ae_restrict_mem d.op.measurableSet,
      ae_restrict_of_ae_restrict_of_subset sub (h.source u e)] with x hx b
  have r := k (u,x) ⟨j,subset_closure hx⟩
  rw [norm_mul]
  exact mul_le_mul r b (norm_nonneg _) ((norm_nonneg _).trans r)

theorem static_continuous (d : Regular D) (sub : D ⊆ W) (h : Balance W 10 M ρ S J)
    (c : ContDiff ℝ ∞ g) (sup : tsupport g ⊆ D) : ContinuousOn (testMass g ρ) I := by
  have z : (0:ℝ) ∈ I := by norm_num [I]
  have l : (10:ℝ) ∈ I := by norm_num [I]
  have i : IntervalIntegrable (testMass g S) volume 0 10 :=
    source_int (f:=fun p => g p.2) d sub h (c.continuous.comp continuous_snd)
      (fun _ _ => sup) z l (by norm_num)
  obtain ⟨j,w⟩ := h.weak g c (compact d sup) (sup.trans sub)
  have p : (0:ℝ) ∈ [[ (0:ℝ), 10 ]] := left_mem_uIcc
  have co := continuousOn_const (c:=testMass g ρ 0) |>.add
    ((intervalIntegral.continuousOn_primitive_interval' i p).add
      (intervalIntegral.continuousOn_primitive_interval' j p))
  rw [uIcc_of_le (show (0:ℝ) ≤ 10 by norm_num)] at co
  apply co.congr
  intro t ht
  exact (sub_eq_iff_eq_add'.mp (w 0 z t ht))

theorem uniformly (d : Regular D) (c : Continuous f) {ε : ℝ} (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ I, ∀ t ∈ I, dist s t < δ →
      ∀ x ∈ D, ‖slice f s x - slice f t x‖ ≤ ε := by
  have k := (isCompact_Icc.prod d.bd.isCompact_closure).uniformContinuousOn_of_continuous
    (c.continuousOn (s:=I ×ˢ closure D))
  obtain ⟨δ,h,b⟩ := Metric.uniformContinuousOn_iff.mp k ε p
  refine ⟨δ,h,?_⟩
  intro s hs t ht m x hx
  have z := subset_closure hx
  rw [← dist_eq_norm]
  exact (b (s,x) ⟨hs,z⟩ (t,x) ⟨ht,z⟩ (by simpa [Prod.dist_eq,h] using m)).le

end Gross.Cone

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

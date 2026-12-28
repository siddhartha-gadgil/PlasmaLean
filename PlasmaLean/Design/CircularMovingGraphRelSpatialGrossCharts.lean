/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossArea

/-! # Uniform gross fractions under a surface area to volume bound -/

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


namespace Gross

/-- The chart may cover the same piece of boundary repeatedly. The
area bound and the flux then both count the multiplicity. -/
structure Chart (X : Angle → Space) (A : Set Space) (K : ℝ) : Prop where
  smooth : ContDiff ℝ 2 X
  regular : Regular A
  positive : 0 < volume.real A
  boundary : frontier A = X '' angularCell
  bound : area X ≤ K * volume.real A

variable {a : Rel.Kernel.Preparation} {c : ℝ} (x : Rel.Kernel.Zone a c 1)

variable {X : Angle → Space} {A : Set Space} {K : ℝ}

theorem area_energy (c : ContDiff ℝ 2 X) :
    energy x X I ≤ area X * ∑ i, load x i (SI.kinetic i) := by
  rw [energy,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => area_bound x c i (SI.smooth i).continuous

theorem Chart.ratio (g : Chart X A K) {Y B : ℝ}
    (p : 0 ≤ B) (h : Y ≤ area X * B) (i : PulseSpecies) :
    Y / initial A i ≤ K * B / (10^20 * launchShare i) := by
  have q := g.positive
  have j := initial_pos q i
  have a : 0 < 10^20 * launchShare i := by cases i <;> norm_num [launchShare]
  refine (div_le_div_of_nonneg_right
    (h.trans (mul_le_mul_of_nonneg_right g.bound p)) j.le).trans_eq ?_
  unfold initial
  field_simp

/-- A single size threshold covers arbitrary, even infinite, collections
of homogeneous cells obeying the same reference area to volume bound. -/
theorem chart_size (K : ℝ) {frac joules : ℝ} (pn : 0 < frac) (pj : 0 < joules) :
    ∀ᶠ D : ℝ in atTop, ∀ (X : Angle → Space) (A : Set Space), Chart X A K →
      ∀ g : Signals, Exact x X A g D → Limited x (D • X) (region A D) g frac joules := by
  have k (Z : ℝ) {δ : ℝ} (p : 0 < δ) : ∀ᶠ D : ℝ in atTop, Z/D ≤ δ :=
    (((tendsto_const_nhds (x:=Z)).div_atTop tendsto_id).eventually
      (gt_mem_nhds p)).mono (fun _ h => h.le)
  let N (i : PulseSpecies) :=
    K * load x (position i) (fun _ => 1) / (10^20 * launchShare i)
  let E := K * (∑ i, load x i (SI.kinetic i)) / (10^20 * launchShare .electron)
  filter_upwards [eventually_ge_atTop (0:ℝ),k (N .deuterium) pn,k (N .tritium) pn,
    k (N .electron) pn,k E pj] with D pd h f e q X A c g a
  apply a.limited c.smooth
  · intro i
    have b : N i / D ≤ frac := by cases i <;> assumption
    exact (div_le_div_of_nonneg_right (c.ratio (load_pos x _ _)
      (area_bound x c.smooth (position i) continuous_const) i) pd).trans b
  exact (div_le_div_of_nonneg_right (c.ratio (Finset.sum_nonneg fun i _ => load_pos x i _)
    (area_energy x c.smooth) .electron) pd).trans q

/-- No a priori common area bound is needed for finitely many charts. -/
theorem finite_charts {ι : Type*} [Finite ι] (X : ι → Angle → Space) (A : ι → Set Space)
    (h : ∀ i, ∃ K, Chart (X i) (A i) K) : ∃ K, ∀ i, Chart (X i) (A i) K := by
  choose b j using h
  obtain ⟨K,k⟩ := (finite_range b).bddAbove
  refine ⟨K,fun i => { j i with bound := ?_ }⟩
  exact (j i).bound.trans (mul_le_mul_of_nonneg_right (k (mem_range_self _)) measureReal_nonneg)

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

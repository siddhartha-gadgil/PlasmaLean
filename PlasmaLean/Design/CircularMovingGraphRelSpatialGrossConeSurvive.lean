/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossConeStep

/-! # Eulerian survival with a signed source inside the moving observation -/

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


/-- A causal subsolution inequality in physical units on any time interval.
The signed source is tested on the moving region, so a local reaction
or electrical work term cannot be confused with motion through a cut. -/
theorem survive (d : Regular D) (sub : D ⊆ W) (h : Channel W M ρ S J)
    (q : Probe D a b f) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    tested f ρ a + (∫ u in a..b, tested f S u) ≤ tested f ρ b := by
  have i := source_int d sub h.toBalance q.regular.continuous q.inside ha hb hab
  have c := tested_continuous d sub h.toBalance q.regular q.inside ha hb
  have k := intervalIntegral.continuousOn_primitive_interval' i left_mem_uIcc
  rw [uIcc_of_le hab] at k
  by_contra! l
  have co : Continuous (fun ε : ℝ => tested f ρ b + ε*(b-a)) := by fun_prop
  have lt : tested f ρ b + 0*(b-a) < tested f ρ a + ∫ u in a..b, tested f S u := by simpa
  have pp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,pe,z⟩ := (pp.and ((co.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually
    (gt_mem_nhds lt))).exists
  let F (u : ℝ) := tested f ρ u - (∫ v in a..u, tested f S v) + ε*u
  have cf : ContinuousOn F (Icc a b) := (c.sub k).add (continuousOn_const.mul continuousOn_id)
  obtain ⟨s,hs,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) cf
  obtain ⟨t,ht,st,v⟩ := step d sub h q ha hb hs (show s < b by
    rcases hs.2.eq_or_lt with e|e
    · subst s
      have y : F a ≤ F b := m (left_mem_Icc.mpr hab)
      unfold F at y
      rw [intervalIntegral.integral_same] at y
      linarith only [y,z]
    exact e) pe
  have y : F t ≤ F s := m ht
  have j (x) (hx : x ∈ Icc a b) : x ∈ [[a,b]] := Icc_subset_uIcc hx
  have e := intervalIntegral.integral_add_adjacent_intervals
    (i.mono_set (uIcc_subset_uIcc left_mem_uIcc (j s hs)))
    (i.mono_set (uIcc_subset_uIcc (j s hs) (j t ht)))
  unfold F at y
  linarith only [y,e,v]

end Gross.Cone

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

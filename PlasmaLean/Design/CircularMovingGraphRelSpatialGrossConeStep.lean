/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossConeDrift

/-! # Strict improvement after any positive linear tilt -/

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


theorem step (d : Regular D) (sub : D ⊆ W) (h : Channel W M ρ S J)
    (q : Probe D a b f) (ha : a ∈ I) (hb : b ∈ I)
    (hs : s ∈ Icc a b) (p : s < b) {ε : ℝ} (e : 0 < ε) :
    ∃ t ∈ Icc a b, s < t ∧
      (∫ u in s..t, tested f S u) < tested f ρ t - tested f ρ s + ε*(t-s) := by
  have j := Icc_subset_Icc ha.1 hb.2
  obtain ⟨δ,pd,w⟩ := control D M e
  obtain ⟨r,pr,g⟩ := uniformly d q.regular.continuous pd
  obtain ⟨v,pv,k⟩ := uniformly d (smooth_clock q.regular).continuous pd
  have a' := static_continuous d sub h.toBalance (smooth (smooth_clock q.regular) s) (q.rate _ hs)
  obtain ⟨u,pu,n⟩ := Metric.continuousWithinAt_iff.mp (a' _ (j hs)) δ pd
  let L := min (min r v) u
  have pl : 0 < L := lt_min (lt_min pr pv) pu
  obtain ⟨t,st,l⟩ := exists_between (lt_min p (lt_add_of_pos_right s pl))
  have ht : t ∈ Icc a b := ⟨hs.1.trans st.le,(lt_min_iff.mp l).1.le⟩
  have dist' (z : ℝ) (hz : z ∈ Icc s t) : dist z s < L := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1)]
    linarith [(lt_min_iff.mp l).2,hz.2]
  have inside := (Icc_subset_Icc hs.1 ht.2).trans j
  have near (z : ℝ) (hz : z ∈ Icc s t) :
      |testMass (slice (clock f) s) ρ z - testMass (slice (clock f) s) ρ s| < δ :=
    by simpa only [Real.dist_eq] using n (inside hz) ((lt_min_iff.mp (dist' z hz)).2)
  have m := drift d sub h q hs ht ha hb st (δ:=δ) (fun z hz =>
    g z (inside hz) s (j hs) (lt_min_iff.mp (lt_min_iff.mp (dist' z hz)).1).1) near
  have o := increment d sub h.toBalance q hs ht (j ht) st (δ:=δ) (fun z hz =>
    k z (inside hz) s (j hs) (lt_min_iff.mp (lt_min_iff.mp (dist' z hz)).1).2)
  have z := (abs_lt.mp (near t (right_mem_Icc.mpr st.le))).1
  refine ⟨t,ht,st,?_⟩
  change _ < _ - testMass (slice f s) ρ s + _
  linarith only [m,o,mul_lt_mul_of_pos_right w (sub_pos.mpr st),
    mul_lt_mul_of_pos_right z (sub_pos.mpr st)]

end Gross.Cone

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

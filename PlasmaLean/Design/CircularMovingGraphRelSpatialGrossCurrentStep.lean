/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentDrift

/-! # Local forward improvement of a compensated potential -/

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

namespace Gross.Current
open scoped Interval
open Gross.Clock Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


variable (e : Evolution D W A M ρ S J)
variable {f : ℝ × Space → ℝ} {F : C(Space,Space)}

include e

theorem Evolution.step (c : ContDiff ℝ ∞ f) (q : Direction F f) (hs : s ∈ I) (hb : b ∈ I)
    (p : s < b) {ε : ℝ} (r : 0 < ε) :
    ∃ t ∈ Icc s b, s < t ∧
      (∫ u in s..t, dues D J S f F u) < Clock.value D f ρ t - Clock.value D f ρ s + ε*(t-s) := by
  have d := e.region.reg
  obtain ⟨δ,pd,w⟩ := Cone.control D M r
  obtain ⟨r,pr,g⟩ := Cone.uniformly d c.continuous pd
  obtain ⟨v,pv,k⟩ := Cone.uniformly d (Cone.smooth_clock c).continuous pd
  have a' := e.continuous (f:=fixed (Cone.slice (Cone.clock f) s))
    ((Cone.smooth (Cone.smooth_clock c) s).comp contDiff_snd)
  obtain ⟨u,pu,n⟩ := Metric.continuousWithinAt_iff.mp (a' _ hs) δ pd
  let L := min (min r v) u
  have pl : 0 < L := lt_min (lt_min pr pv) pu
  obtain ⟨t,st,l⟩ := exists_between (lt_min p (lt_add_of_pos_right s pl))
  have j : t ∈ Icc s b := ⟨st.le,(lt_min_iff.mp l).1.le⟩
  have ht := Icc_subset_Icc hs.1 hb.2 j
  have h (z : ℝ) (hz : z ∈ Icc s t) : dist z s < L := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1)]
    linarith [(lt_min_iff.mp l).2,hz.2]
  have inside := Icc_subset_Icc hs.1 ht.2
  have near (z : ℝ) (hz : z ∈ Icc s t) :
      |Clock.value D (fixed (Cone.slice (Cone.clock f) s)) ρ z - Clock.value D (fixed (Cone.slice (Cone.clock f) s)) ρ s| < δ :=
    by simpa only [Real.dist_eq] using n (inside hz) ((lt_min_iff.mp (h z hz)).2)
  have m := e.drift c q hs ht st (δ:=δ) (fun z hz =>
    g z (inside hz) s hs (lt_min_iff.mp (lt_min_iff.mp (h z hz)).1).1) near
  have o := e.increment c ht st (δ:=δ) (fun z hz =>
    k z (inside hz) s hs (lt_min_iff.mp (lt_min_iff.mp (h z hz)).1).2)
  have z := (abs_lt.mp (near t (right_mem_Icc.mpr st.le))).1
  refine ⟨t,j,st,?_⟩
  linarith only [m,o,mul_lt_mul_of_pos_right w (sub_pos.mpr st),
    mul_lt_mul_of_pos_right z (sub_pos.mpr st)]

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionStep

/-! # Smooth compensated tests control the joint action budget -/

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

include e

theorem Data.improve_fee (q : ContDiff ℝ ∞ f) (h : Directional F f)
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    Clock.value D f ρ a + (∫ u in a..b, taxed D ρ J S f F u) ≤ Clock.value D f ρ b := by
  have i : IntervalIntegrable (taxed D ρ J S f F) volume a b :=
    (e.source q.continuous ha hb hab).sub (e.fee_int F ha hb)
  have c := (e.continuous q).mono (Icc_subset_Icc ha.1 hb.2)
  have k := intervalIntegral.continuousOn_primitive_interval' i left_mem_uIcc
  rw [uIcc_of_le hab] at k
  by_contra! l
  have co : Continuous (fun ε : ℝ => Clock.value D f ρ b + ε*(b-a)) := by fun_prop
  have lt : Clock.value D f ρ b + 0*(b-a) < Clock.value D f ρ a + ∫ u in a..b, taxed D ρ J S f F u := by simpa
  have pp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,pe,z⟩ := (pp.and ((co.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually
    (gt_mem_nhds lt))).exists
  let G (u : ℝ) := Clock.value D f ρ u - (∫ v in a..u, taxed D ρ J S f F v) + ε*u
  have cf : ContinuousOn G (Icc a b) := (c.sub k).add (continuousOn_const.mul continuousOn_id)
  obtain ⟨s,hs,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) cf
  obtain ⟨t,ht,st,v⟩ := e.fee_step q h (Icc_subset_Icc ha.1 hb.2 hs) hb (show s < b by
    rcases hs.2.eq_or_lt with x|x
    · subst s
      have y : G a ≤ G b := m (left_mem_Icc.mpr hab)
      unfold G at y
      rw [intervalIntegral.integral_same] at y
      linarith only [y,z]
    exact x) pe
  have j : t ∈ Icc a b := ⟨hs.1.trans ht.1,ht.2⟩
  have y : G t ≤ G s := m j
  have d (x) (hx : x ∈ Icc a b) : x ∈ [[a,b]] := Icc_subset_uIcc hx
  have l := intervalIntegral.integral_add_adjacent_intervals
    (i.mono_set (uIcc_subset_uIcc left_mem_uIcc (d s hs)))
    (i.mono_set (uIcc_subset_uIcc (d s hs) (d t j)))
  unfold G at y
  linarith only [y,l,v]

theorem Data.smooth_action (q : ContDiff ℝ ∞ f) (h : Directional F f)
    (s t : Time) (l : s ≤ t) :
    (∫ z, f z ∂Clock.total D ρ S s) ≤
      (∫ z, f z ∂Clock.total D ρ S t) + e.bill.quote s t F := by
  have a := e.improve_fee q h s.property t.property l
  unfold taxed at a
  rw [intervalIntegral.integral_sub (e.source q.continuous s.property t.property l)
    (e.fee_int F s.property t.property)] at a
  rw [e.price_eval]
  linarith only [a,e.region.increment e.law s t l q.continuous]

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

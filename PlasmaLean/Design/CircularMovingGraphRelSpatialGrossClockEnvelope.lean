/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockOrder

/-! # A continuous envelope over future states -/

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


/-- Penalizing a violation of the light-cone condition gives a
continuous increasing probe, even for nonconvex compact sets. -/
theorem envelope (c : IsCompact K) (ne : K.Nonempty)
    (f : Test) {L : ℝ} (p : 0 ≤ L) :
    ∃ h : Test, Growing h ∧ (∀ x ∈ K, h x ≤ f x) ∧
      ∀ x, ∃ y ∈ K, h x = f y + L*defect x y := by
  have k (x : ℝ × Space) : Continuous (fun y => f y + L*defect x y) := by
    unfold defect
    fun_prop
  choose u m lo using fun x => c.exists_isMinOn ne (k x).continuousOn
  let h x := f (u x) + L*defect x (u x)
  have e (x y : ℝ × Space) : h x ≤ h y + L*defect x y := by
    have a : f (u x) + L*defect x (u x) ≤ f (u y) + L*defect x (u y) := lo x (m y)
    unfold h
    linarith only [a,mul_le_mul_of_nonneg_left (defect_triangle x y (u y)) p]
  let B : ℝ≥0 := ⟨L*(1+SI.light),mul_nonneg p (add_nonneg zero_le_one light_pos.le)⟩
  have b (x y) : h x - h y ≤ (B:ℝ)*dist x y := by
    change _ ≤ L*(1+SI.light)*dist x y
    linarith only [e x y,mul_le_mul_of_nonneg_left (defect_bound x y) p]
  have w : LipschitzWith B h := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,abs_le]
    have v := b y x
    rw [dist_comm y x] at v
    exact ⟨by linarith only [v],b x y⟩
  refine ⟨⟨h,w.continuous⟩,?_,?_,fun x => ⟨u x,m x,rfl⟩⟩
  · intro x y l
    have a := e x y
    rw [defect_zero.mpr l,mul_zero,add_zero] at a
    exact a
  intro x hx
  have q : h x ≤ f x + L*defect x x := lo x hx
  rwa [defect_zero.mpr (refl x),mul_zero,add_zero] at q

/-- On a compact family a single penalty suffices for any strictly
positive cost on feasible histories. -/
theorem penalty {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {v w : Y → ℝ} (cv : Continuous v) (cw : Continuous w) (p : ∀ y, 0 ≤ w y)
    (h : ∀ y, w y = 0 → 0 < v y) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y, 0 < v y + L*w y := by
  by_cases k : {y | v y ≤ 0}.Nonempty
  · obtain ⟨a,ha,m⟩ := (isClosed_le cv continuous_const).isCompact.exists_isMinOn k cw.continuousOn
    have wa : 0 < w a := (p a).lt_of_ne (fun e => (h a e.symm).not_ge ha)
    obtain ⟨C,j⟩ := isCompact_univ.exists_bound_of_continuousOn cv.continuousOn
    refine ⟨(|C|+1) / w a,by positivity,?_⟩
    intro y
    by_cases u : v y ≤ 0
    · have l := mul_le_mul_of_nonneg_left (show w a ≤ w y from m u)
        (show 0 ≤ (|C|+1)/w a by positivity)
      rw [div_mul_cancel₀ _ wa.ne'] at l
      have b := j y (mem_univ y)
      rw [Real.norm_eq_abs] at b
      linarith only [l,(abs_le.mp b).1,le_abs_self C]
    exact add_pos_of_pos_of_nonneg (lt_of_not_ge u) (mul_nonneg (by positivity) (p _))
  exact ⟨0,le_rfl,fun y => by simpa using (lt_of_not_ge (fun a => k ⟨y,a⟩) : 0 < v y)⟩

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

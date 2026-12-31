/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialSlope

/-! # A common compact momentum and slope bound for every chosen cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular


open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction (Parameters)
open Pulse.Exterior

variable {s : Finset Space} {U E : Set Space} {d : ℝ} {g : Space → Space → ℝ}
    {a : Preparation} {sensor : Sensors} {P : Parameters} {T L : ℝ}
    {Y : Space → Pulse.Exterior.Profile} {V : Space → ℝ → Cell}

def Controls (Y : Pulse.Exterior.Profile) (H : ℝ) :=
  ∀ (t : ℝ) (y : Species.Momentum), |value Y t y| ≤ H ∧ |dt Y t y| ≤ H ∧
    (H < ‖y.2‖ → value Y t y = 0 ∧ dt Y t y = 0)

theorem controls_one {f : ℝ × Space → ℝ} (c : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    ∀ᶠ H : ℝ in atTop, ∀ z, |f z| ≤ H ∧ |fderiv ℝ f z (1,0)| ≤ H ∧
      (H < ‖z.2‖ → f z = 0 ∧ fderiv ℝ f z (1,0) = 0) := by
  let K := tsupport f ∪ tsupport (fderiv ℝ f)
  have b : IsCompact K := k.isCompact.union (k.fderiv ℝ).isCompact
  obtain ⟨A,i⟩ := b.exists_bound_of_continuousOn c.continuous.continuousOn
  obtain ⟨B,j⟩ := b.exists_bound_of_continuousOn
    ((c.continuous_fderiv (by simp)).clm_apply
      (show Continuous (fun _ : ℝ × Space => ((1,0) : ℝ × Space)) from continuous_const)).continuousOn
  obtain ⟨R,l⟩ := b.exists_bound_of_continuousOn continuous_snd.continuousOn
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop A,eventually_ge_atTop B,
    eventually_ge_atTop R] with H h a t r z
  by_cases u : z ∈ K
  · exact ⟨(Real.norm_eq_abs _).symm.trans_le ((i z u).trans a),
      (Real.norm_eq_abs _).symm.trans_le ((j z u).trans t),
      fun w => False.elim ((l z u).trans r |>.not_gt w)⟩
  rw [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport f from fun n => u (Or.inl n)),
    image_eq_zero_of_notMem_tsupport
      (show z ∉ tsupport (fderiv ℝ f) from fun n => u (Or.inr n))]
  simp [h]

theorem controls (s : Finset Space)
    (r : ∀ j, ReferenceCell a sensor P T L (Y j) (V j)) :
    ∀ᶠ H : ℝ in atTop, ∀ j ∈ s, Controls (Y j) H := by
  rw [eventually_all_finset]
  intro j _
  have h : ∀ᶠ H : ℝ in atTop, ∀ i z, |Y j i z| ≤ H ∧ |fderiv ℝ (Y j i) z (1,0)| ≤ H ∧
      (H < ‖z.2‖ → Y j i z = 0 ∧ fderiv ℝ (Y j i) z (1,0) = 0) :=
    eventually_all.mpr fun i => controls_one ((r j).smooth i) ((r j).compact i)
  exact h.mono fun _ u t y => u y.1 (t,y.2)

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

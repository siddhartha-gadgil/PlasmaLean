/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticNecessary
public import PlasmaLean.Design.CircularShellFluxLift

/-! # Oscillation estimates via a Lipschitz cover of a surface -/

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

namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

open Metric Axis

open Real CoilControl.SmoothBoundary Fields.QSRank

/-- A local one-point slope bound on a compact convex region implies
the same global estimate. No derivative of the covering map is needed. -/
theorem compact_slope {S : Set AnglePoint} (cp : IsCompact S) (cv : Convex ℝ S)
    {f : AnglePoint → ℝ} {L : ℝ}
    (loc : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, y ∈ S → |f y - f x| ≤ L * dist y x)
    {x y : AnglePoint} (hx : x ∈ S) (hy : y ∈ S) :
    f y - f x ≤ L * dist y x := by
  have cf : ContinuousOn f S := by
    intro z hz
    apply tendsto_iff_dist_tendsto_zero.mpr
    have e : Tendsto (fun w => L * dist w z) (𝓝[S] z) (𝓝 0) := by
      simpa [Pi.mul_def] using ((continuous_const.mul
        (continuous_id.dist (continuous_const (y := z)))).continuousWithinAt
          (s:=S) (x:=z) : ContinuousWithinAt (fun w => L * dist w z) S z).tendsto
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ e
    filter_upwards [(loc z hz).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with w k hw
    rw [Real.dist_eq]
    exact k hw
  apply le_of_forall_pos_le_add
  intro ε pe
  by_cases ex : x = y
  · subst y; simp [pe.le]
  have p := dist_pos.mpr (Ne.symm ex)
  let A := L + ε / dist y x
  have a : L < A := lt_add_of_pos_right _ (div_pos pe p)
  obtain ⟨z,hz,m⟩ := cp.exists_isMaxOn ⟨x,hx⟩
    (cf.sub (continuousOn_const (c:=A) |>.mul
      (continuous_id.dist (continuous_const (y:=x))).continuousOn))
  have e : z = x := by
    by_contra ne
    have dz := dist_pos.mpr ne
    have v : Tendsto (AffineMap.lineMap (k:=ℝ) z x) (𝓝[>] 0) (𝓝 z) := by
      simpa only [AffineMap.lineMap_apply_zero] using
        (AffineMap.lineMap_continuous (R:=ℝ) (p:=z) (q:=x)).continuousWithinAt
          (s:=Ioi 0) (x:=0) |>.tendsto
    obtain ⟨t,u,pt,lt⟩ := ((v.eventually (loc z hz)).and
      ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
      ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds))).exists
    have pos : 0 < t := pt
    have mt := cv.lineMap_mem hz hx (show t ∈ Icc 0 1 from ⟨pos.le,lt.le⟩)
    have d := m mt
    have r := (abs_le.mp (u mt)).1
    simp only [mem_ofPred_eq,Pi.mul_apply,Pi.sub_apply,id_eq] at d
    rw [dist_lineMap_left,Real.norm_of_nonneg pos.le] at r
    rw [dist_lineMap_right,Real.norm_of_nonneg (sub_nonneg.mpr lt.le)] at d
    linarith only [r,d,mul_lt_mul_of_pos_right a (mul_pos pos dz)]
  subst z
  have d := m hy
  simp only [mem_ofPred_eq,Pi.mul_apply,Pi.sub_apply,id_eq] at d
  rw [dist_self,mul_zero,sub_zero] at d
  dsimp only [A] at d
  rw [add_mul,div_mul_cancel₀ _ p.ne'] at d
  linarith only [d]

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

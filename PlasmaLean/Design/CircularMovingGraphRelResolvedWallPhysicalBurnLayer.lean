/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnCells

/-! # An integrable initial layer costs uniformly little on every time interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast
/-- Only a bounded rate is needed at very early times, even though
the limiting phase-space density has an initial layer. -/
theorem initial_layer {P C : ℝ} (p : 0 ≤ P) (c : 0 ≤ C) (e : 0 < η) :
    ∃ s ∈ Ioo (0 : ℝ) 10, ∃ δ > (0 : ℝ),
    ∀ g : ℝ → ℝ, IntervalIntegrable g volume 0 10 →
    (∀ u ∈ Icc (0 : ℝ) 10, |g u| ≤ P) →
    (∀ u ∈ Icc s (10 : ℝ), |g u| ≤ C * δ) →
    ∀ t ∈ Icc (0 : ℝ) 10, |∫ u in (0 : ℝ)..t, g u| < η := by
  let s := min 1 (η / (2 * (P + 1)))
  let δ := η / (20 * (C + 1))
  have hs : 0 < s := by unfold s; positivity
  have sh : s < 10 := (min_le_left ..).trans_lt (by norm_num)
  have hd : 0 < δ := by unfold δ; positivity
  have a : P*s < η/2 := by
    have l := (le_div_iff₀ (by positivity : 0 < 2 * (P + 1))).mp
      (show s ≤ η / (2 * (P+1)) from min_le_right ..)
    linarith
  have b : C*δ*10 < η/2 := by
    have l : δ * (20 * (C+1)) = η := div_mul_cancel₀ η (by positivity)
    linarith
  refine ⟨s,⟨hs,sh⟩,δ,hd,?_⟩
  intro g i h j t ht
  have early (v : ℝ) (p₀ : 0 ≤ v) (l : v ≤ s) : |∫ u in (0 : ℝ)..v, g u| < η/2 := by
    rw [← Real.norm_eq_abs]
    refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C:=P) ?_) ?_
    · intro u hu
      rw [uIoc_of_le p₀] at hu
      rw [Real.norm_eq_abs]
      exact h u ⟨hu.1.le,hu.2.trans (l.trans sh.le)⟩
    rw [sub_zero,abs_of_nonneg p₀]
    exact (mul_le_mul_of_nonneg_left l p).trans_lt a
  rcases le_total t s with l | l
  · exact (early t ht.1 l).trans (half_lt_self e)
  have late : |∫ u in s..t, g u| < η/2 := by
    rw [← Real.norm_eq_abs]
    refine lt_of_le_of_lt
      (intervalIntegral.norm_integral_le_of_norm_le_const (C:=C*δ) ?_) ?_
    · intro u hu
      rw [uIoc_of_le l] at hu
      rw [Real.norm_eq_abs]
      exact j u ⟨hu.1.le,hu.2.trans ht.2⟩
    rw [abs_of_nonneg (sub_nonneg.mpr l)]
    exact (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (mul_nonneg c hd.le)).trans_lt b
  have q : IntervalIntegrable g volume 0 s := i.mono_set (by
    rw [uIcc_of_le hs.le,uIcc_of_le (by norm_num : (0 : ℝ) ≤ 10)]
    exact Icc_subset_Icc_right sh.le)
  have u : IntervalIntegrable g volume s t := i.mono_set (by
    rw [uIcc_of_le l,uIcc_of_le (by norm_num : (0 : ℝ) ≤ 10)]
    exact Icc_subset_Icc hs.le ht.2)
  rw [← intervalIntegral.integral_add_adjacent_intervals q u]
  exact (abs_add_le ..).trans_lt (by linarith only [early s hs.le le_rfl,late])

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

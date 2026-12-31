/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnRim
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureBand

/-! # Sufficient size of the unchanged volume for strict gain -/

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
variable {n P m₀ C l H : ℝ} {z : Space} {A : Space →ₗ[ℝ] Space}

/-- A sufficient condition in reference volumes. Only the *fraction*
modified at launch enters this test. -/
def SmallRim (x : Zone v.a c 1) (y : Zone v.a c 0.9) (C : ℝ) (W : Set Space) :=
  16.398 * 50 * C * volume.real W <
    gainSlack x y * (Stability.pulseVolume v.v - volume.real W)

theorem surplus (d : Loaded b W S w Λ) (bw : Bornology.IsBounded W) (mw : MeasurableSet W)
    (cap : NumberCap J x C) (h : M * (w / Λ) ≤ 1 / 2) (l : SmallRim x y C W) :
    Surplus d y := by
  have p := d.length
  let D := (expand Λ W)ᶜ
  have j := mul_lt_mul_of_pos_left l (pow_pos p 3)
  have e := mul_le_mul_of_nonneg_left (stock_floor v p bw mw) (gainSlack_pos x y).le
  have k := reference_gain x y Λ D
  have t := stock_bound d bw mw cap h
  unfold Surplus
  unfold D at k
  linarith only [j,e,k,t]

theorem small_rim (x : Zone v.a c 1) (y : Zone v.a c 0.9) (c : 0 < C) :
    ∃ δ > 0, ∀ r ∈ Ioc (0 : ℝ) δ, SmallRim x y C (thickening r (faces v)) := by
  obtain ⟨z,hz⟩ := v.inhabited
  have m : (core v.v.R v.v.z).Nonempty :=
    ⟨z,v.pair.inside (subset_closure (v.pair.nest (subset_closure hz)))⟩
  have t := Stability.pulseVolume_pos m
  obtain ⟨η,A,p,b,h⟩ := band_volume v
  have j := gainSlack_pos x y
  let K := 16.398 * 50 * C + gainSlack x y
  have q : 0 < K := by unfold K; positivity
  let a := gainSlack x y * Stability.pulseVolume v.v
  have u : 0 < a := mul_pos j t
  obtain ⟨δ,s,k⟩ := exists_between (lt_min p (by positivity : 0 < a / (K*A)))
  refine ⟨δ,s,?_⟩
  intro r hr
  have i := h ⟨hr.1,hr.2.trans (lt_min_iff.mp k).1.le⟩
  have l := (lt_div_iff₀ (mul_pos q b)).mp (hr.2.trans_lt (lt_min_iff.mp k).2)
  have f := mul_le_mul_of_nonneg_left i q.le
  unfold SmallRim
  unfold a K at l
  unfold K at f
  linarith only [l,f]

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

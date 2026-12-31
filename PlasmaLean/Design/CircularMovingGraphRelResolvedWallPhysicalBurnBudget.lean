/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnCells

/-! # The launch calibration is independent of energetic clearance -/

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

namespace Loaded
open Setup Stability PhotonCost
variable (d : Loaded b W S w Λ) {r : d.Evolution L hi α} {u' : ℝ → Space → Cell}

theorem start_measure (tr : r.Traced u') (i : Fin 6)
    {a : Space → ℝ} (c : ContDiff ℝ ∞ a) :
    Integrable (fun z => ∫ p, u' 0 z (i,p) * a p) := by
  let b : ContDiffBump (0:Space) := ⟨|L|+1,|L|+2,by positivity,by linarith⟩
  let d : Every.Sensor := ⟨i,fun p => b p * a p,b.contDiff.mul c,
    b.hasCompactSupport.mul_right⟩
  apply (Every.read_int tr d 0).congr
  filter_upwards with z
  rw [Every.Sensor.read_eq]
  apply integral_congr_ae
  filter_upwards [species_ae (tr.support 0 z) i] with p h
  change (b p*a p) • u' 0 z (i,p) = _
  by_cases y : p ∈ closedBall (0:Space) L
  · rw [b.one_of_mem_closedBall (closedBall_subset_closedBall
      (show L ≤ |L|+1 by linarith [le_abs_self L]) y),one_mul,smul_eq_mul,mul_comm]
  rw [h y,smul_zero,zero_mul]

theorem stock_int (tr : r.Traced u') :
    Integrable (fun z => cellHeat (u' 0 z)) := by
  apply integrable_finsetSum
  exact fun i _ => d.start_measure tr i.castSucc.castSucc
    (shellK_smooth (masses_pos i.castSucc.castSucc))

theorem all_int (tr : r.Traced u') :
    Integrable (fun z => totalHeat (u' 0 z)) := by
  apply integrable_finsetSum
  exact fun i _ => d.start_measure tr i (shellK_smooth (masses_pos i))

theorem split_stock (tr : r.Traced u') :
    Setup.stock u' Λ 0 = electrons u' Λ / 2 ∧ Setup.stock u' Λ 1 = electrons u' Λ / 2 ∧
    Setup.stock u' Λ 2 = electrons u' Λ ∧ ∀ i : Fin 6, 3 ≤ i → Setup.stock u' Λ i = 0 := by
  have j (i : Fin 6) (h : ∀ᵐ z, rawCount (u' 0 z) i = rawCount (u' 0 z) 2 / 2) :
      Setup.stock u' Λ i = electrons u' Λ / 2 := by
    rw [Setup.stock,Stability.electrons,integral_congr_ae h,integral_div]
    ring
  have h := d.readings tr
  refine ⟨j 0 (h.mono fun _ hz => hz.deuterons),j 1 (h.mono fun _ hz => hz.tritons),rfl,?_⟩
  intro i hi
  rw [Setup.stock,integral_eq_zero_of_ae (h.mono fun _ hz => hz.absent i hi),zero_div]

theorem thermal_eq (tr : r.Traced u') :
    six_heat u' Λ = Stability.heat u' Λ := by
  rw [six_heat,Stability.heat,integral_congr_ae ((d.readings tr).mono fun _ h => h.stocks)]

theorem start_ceiling (tr : r.Traced u') :
    Stability.heat u' Λ ≤ 48.84 * electrons u' Λ := by
  have j := integral_mono_ae (d.stock_int tr) ((d.number_int tr 2).const_mul 48.84)
    ((d.readings tr).mono fun _ h => h.budget)
  rw [integral_const_mul] at j
  rw [Stability.heat,Stability.electrons,mul_div_assoc']
  exact div_le_div_of_nonneg_right j (pow_pos d.length 3).le

end Loaded

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

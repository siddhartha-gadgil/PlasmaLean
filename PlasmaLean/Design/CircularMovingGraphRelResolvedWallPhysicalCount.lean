/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalStock

/-! # Rate-independent startup inventory for the four thermal path laws -/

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
open scoped Classical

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
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {D U : Set Space} {i : Fin 4} {E P : Measure Book}
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

/-- Total physical electron count of the launch, directly in terms of
the prepared phase function. No rate or solution choice occurs here. -/
def count (x : Zone v.a c 1) (J : Gaps u) (ε w Λ : ℝ) (S : ℝ → Ray.MatrixField) :=
  10^20 * (SI.light^3 * ∫ a : Space, ∫ p : Space,
    launch x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) (a,2,p))

/-- Relative initial inventories per electron for D, T, e and ash. -/
def share (i : Fin 4) : ℝ :=
  if i = 2 then 1 else if i = 3 then 0 else 1/2

/-- Actual particle counts, including the cubic SI volume conversion,
coincide with this rate-independent expression. -/
theorem count_eq (r : Measurement d) :
    Setup.particles r.cells 2 = count x J ε w Λ S := by
  rw [Setup.particles,integral_const_mul,Setup.change_units (fun a => rawCount a 2),count]
  congr 2
  apply integral_congr_ae
  filter_upwards [d.origin_at_zero r.traces] with a h
  rw [← h]
  exact integral_congr_ae (species_ae (d.origin_ae a) 2)

/-- The denominator is strictly positive for every measured pulse. -/
theorem count_pos (r : Measurement d) : 0 < count x J ε w Λ S := by
  rw [← count_eq r,Setup.particles_eq d.length]
  have pc := (Setup.budget r.traces).count_pos
  exact mul_pos (mul_pos (by positivity) (pow_pos (mul_pos light_pos d.length) 3)) pc

/-- D and T each start at half the electron count and thermal helium
starts empty. All four slots share one positive normalization. -/
theorem shares (r : Measurement d) (i : Fin 4) :
    Setup.particles r.cells i.castSucc.castSucc = share i * count x J ε w Λ S := by
  rw [← count_eq r,Setup.particles_eq d.length,Setup.particles_eq d.length]
  obtain ⟨a,c,e,z⟩ := Setup.count_eq r.traces
  have h := z 3 (by norm_num)
  fin_cases i
  · change _ * Setup.stock r.cells Λ 0 = (1/2:ℝ) * _
    rw [a,e]
    ring
  · change _ * Setup.stock r.cells Λ 1 = (1/2:ℝ) * _
    rw [c,e]
    ring
  · change _ = (1:ℝ) * _
    rw [one_mul]
    rfl
  · change _ * Setup.stock r.cells Λ 3 = (0:ℝ) * _
    rw [h,mul_zero,zero_mul]

variable {r : Measurement d} {s : SI.System univ}

/-- The actual sample mass for the shared Brownian observation region. -/
theorem Global.count_sample (g : Global r s) (i : Fin 4) :
    (Gross.Tree.Kinetic.sample (domain b.R Λ) s i 0).real univ =
      share i * count x J ε w Λ S :=
  (g.stock i).trans (shares r i)

/-- A geometry-only lower bound for normalization. The volume is that of
the reference outer gas region, before converting to physical units. -/
theorem count_floor (r : Measurement d) :
    10^20 * (SI.light*Λ)^3 * ((21.6/48.84) * volume.real (outsideRegion v)) ≤
      count x J ε w Λ S := by
  rw [← count_eq r,Setup.particles_eq d.length]
  have h := (Setup.integrated_floor r.traces).trans (Setup.budget r.traces).energy
  have j := light_pos
  have l := d.length
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change _ ≤ Stability.electrons r.cells Λ
  linarith only [h]

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

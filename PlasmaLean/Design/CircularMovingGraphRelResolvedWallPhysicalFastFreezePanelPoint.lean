/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezePanelCell
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeHotPoint

/-! # Gate-independent kinetic excess through scalar moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open scoped Classical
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

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}



variable {N : ℝ} {P : Parameters} {T B : ℝ} {U V : Cell}


/-- Kinetic price at the actual pair rate. The heat ceiling is 22.5 times
the electron density cap and each fuel number is at most half this cap. -/
def panelIn (N : ℝ) := 2.1315375 * N^2

theorem panel_bound {v a b c d : ℝ} (n : 0 ≤ N)
    (p : 0 ≤ a) (q : 0 ≤ b) (r : 0 ≤ c) (s : 0 ≤ d)
    (k : v ≤ N/2*(22.5*N) + (22.5*N)*(a+b) + 4*(c+d)) :
    18.947*0.01*v ≤ panelIn N + (1+4.3*N)*(a+b+(c+d)) := by
  rw [panelIn]
  linarith only [k,p,q,r,s,mul_nonneg n p,mul_nonneg n q,mul_nonneg n r,mul_nonneg n s]

theorem panel_bounded_excess (a : Calibrated) (h : Packed P T L U) (q : P.q = 0.01)
    (p : 0 ≤ N) (x : rawCount V 0 ≤ N/2) (y : rawCount V 1 ≤ N/2)
    (b : Box B V) (w : fuelHeat V ≤ 22.5*N) :
    Operation.produced a P U - 3500 * Operation.events a P U ≤ panelIn N + (1+4.3*N) *
      (|rawCount U 0 - rawCount V 0| + |rawCount U 1 - rawCount V 1| +
      (|Inventory.read 0 (shellK Collision.D) U - Inventory.read 0 (shellK Collision.D) V| +
       |Inventory.read 1 (shellK Collision.T) U - Inventory.read 1 (shellK Collision.T) V|)) := by
  rw [Operation.events,Operation.produced]
  by_cases u : rawGate a U = 0
  · rw [u,zero_mul,zero_mul,mul_zero,sub_zero,panelIn]
    positivity
  obtain ⟨g,j⟩ := ((Operation.witness h.nonneg L).theta a).bound 0 U
  rw [(Operation.cover h).gate] at g j
  have d := Inventory.count_nonneg h.box 0
  have t := Inventory.count_nonneg h.box 1
  have m := heat_nonneg h.box 0 Collision.D
  have n := heat_nonneg h.box 1 Collision.T
  have i := WallBirth.gate_count a h u 0 (by norm_num)
  have k := WallBirth.gate_count a h u 1 (by norm_num)
  have e := mul_le_mul_of_nonneg_left (panel_excess h) g
  rw [mul_add,mul_left_comm _ 3500] at e
  apply le_trans (sub_le_iff_le_add'.mpr e)
  apply le_trans (mul_le_of_le_one_left (by have := P.hq; positivity) j)
  rw [q]
  apply panel_bound p (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
  have m' := heat_nonneg b 0 Collision.D
  have n' := heat_nonneg b 1 Collision.T
  rw [fuelHeat] at w
  have a₀ := heat_gap d i x (k:=Inventory.read 1 (shellK Collision.T) U) n'
    ((le_add_of_nonneg_left m').trans w)
  have a₁ := heat_gap t k y (k:=Inventory.read 0 (shellK Collision.D) U) m'
    ((le_add_of_nonneg_right n').trans w)
  linarith only [a₀,a₁,mul_le_mul_of_nonneg_left w p]

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

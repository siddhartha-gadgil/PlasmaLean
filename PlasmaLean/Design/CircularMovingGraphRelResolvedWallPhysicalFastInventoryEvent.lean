/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryReadings

/-! # Finite event ceiling from actual charged occupancies -/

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
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}


namespace Inventory

variable {P : Parameters} {U : Cell} {B : ℝ} {a : Calibrated}

theorem count_nonneg (h : Box B U) (i : Fin 6) : 0 ≤ rawCount U i :=
  integral_nonneg_of_ae ((species_ae h i).mono fun _ m => m.1)

theorem product_cap (h : Box B U) (r : rawGate a U ≠ 0) :
    rawCount U 0 * rawCount U 1 ≤ 4 := by
  have p : rawCount U 0 + rawCount U 1 + rawCount U 2 +
      rawCount U 3 + rawCount U 4 < 4 := by
    by_contra! q
    have m := Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr q) (show 0 ≤ (1.9:ℝ)⁻¹ by norm_num))
    exact r (by simp only [rawGate,m,zero_mul])
  have b : rawCount U 0 + rawCount U 1 ≤ 4 := by
    linarith only [p,count_nonneg h 2,count_nonneg h 3,count_nonneg h 4]
  have w := sq_le_sq₀ (add_nonneg (count_nonneg h 0) (count_nonneg h 1))
    (by norm_num : (0:ℝ) ≤ 4)
  nlinarith only [w.mpr b,sq_nonneg (rawCount U 0 - rawCount U 1)]

open Rel.Kernel.Local

theorem raw_event_le (h : Box B U) (P : Parameters) :
    rawScore P 1 U ≤ P.K * (rawCount U 0 * rawCount U 1) := by
  have i (j : Fin 6) : Integrable (fun p => U (j,p)) volume :=
    Measure.ae_count_iff.mp (L1.integrable_coeFn U).prod_right_ae j
  have k (j : Fin 6) : normOne volume (fun p => U (j,p)) = rawCount U j :=
    integral_congr_ae ((species_ae h j).mono fun _ q => Real.norm_of_nonneg q.1)
  have z := (scaledRate_bound P.hc P.q).norm (i 0) (i 1)
  rw [k,k] at z
  rw [rawScore,mul_one]
  exact (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans z)

theorem event_le (a : Calibrated) (p : Packed P B L U) (q : P.q = 0.01) :
    Operation.events a P U ≤ 0.676 := by
  obtain ⟨g,j⟩ := ((Operation.witness p.nonneg L).theta a).bound 0 U
  rw [(Operation.cover p).gate] at g j
  rw [Operation.events]
  by_cases u : rawGate a U = 0
  · rw [u,zero_mul]; norm_num
  have b := (raw_event_le p.box P).trans
    (mul_le_mul_of_nonneg_left (product_cap p.box u) P.nonneg.1)
  rw [Parameters.K,q,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 0.01)] at b
  have s := mul_le_mul_of_nonneg_left b g
  linarith only [s,j]

end Inventory
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

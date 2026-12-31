/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueDistance
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallShiftSeries

/-! # Path displacement from the thermal entry in SI coordinates -/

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

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion

namespace Shift
variable {U D : Set Space} {i : Fin 4} {P E : Measure Book} {δ l A C : ℝ}
    {Q : Fin 4 → Measure Book}

def Threshold (ε K L δ l : ℝ) :=
  ∑ i : Fin 4, |WallDiffusion.expPrice i L δ (capForce ε K i) l|

theorem threshold_nonneg (ε K L δ l : ℝ) : 0 ≤ Threshold ε K L δ l :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem guard (p : 0 < L) (k : 0 ≤ K) (h : 0 < δ) (u : 0 < η)
    (j : 0 ≤ l) (z : ∀ i, i ≠ 5 → Threshold ε K L δ l / η ^ 2 ≤ α i)
    {a : ℝ} (e : a ∈ Icc η 1) : Guard ε K L (a * δ) (l * (a / η) ^ 2) α := by
  intro y
  let B := fun i : Fin 4 => WallDiffusion.expPrice i L δ (capForce ε K i) l
  have v : B y ≤ Threshold ε K L δ l := (le_abs_self _).trans
    (Finset.single_le_sum (f:=fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y))
  exact (Fast.Charged.price_gaussian y p h (capForce_nonneg ε k y) j u e).trans
    ((div_le_div_of_nonneg_right v (sq_nonneg η)).trans
      (z y.castSucc.castSucc (by fin_cases y <;> norm_num)))

/-- A birth-relative displacement bound for every measured path law of
the physical evolution. The threshold for this part uses four rates. -/
theorem cohorts (r : Physical d L hi α K) (a : b.Q ≤ L) (k : 0 ≤ K)
    (o : Cuts.Regular D) (q : Process D r.system i P)
    (h : 0 < δ) (u : 0 < η) (j : 1 ≤ l)
    (g : ∀ z ∈ Icc η (1 : ℝ), Guard ε K L (z * δ) (l * (z / η) ^ 2) α) :
    Cohorts P δ l η := by
  intro z e G b₀
  have p := mul_pos (u.trans_le e.1) h
  have m : 1 ≤ l * (z / η) ^ 2 :=
    one_le_mul_of_one_le_of_one_le j (one_le_pow₀ ((one_le_div u).mpr e.1))
  exact from_origin o q (Physical.positive_cap b a) p (capForce_nonneg ε k i) m
    (g z e i) (r.frequency i) (r.occupied_support o i) (ae_of_all _ (r.force_bound i)) b₀

end Shift

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

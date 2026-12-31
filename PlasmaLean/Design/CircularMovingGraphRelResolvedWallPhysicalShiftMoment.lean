/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftJoint
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallShiftTrace

/-! # Physical trace of displacement relative to each entry -/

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

def totalPrice (b : Family J x (Spatial.chargeUnit ε) M 10)
    (S : ℝ → Ray.MatrixField) (w Λ L K : ℝ) :=
  ∑ i, |tracePrice i L (capForce ε K i) * entries b S w Λ i|

/-- The rate multiplying the variance is species-specific. -/
theorem variance (r : Physical d L hi α K) (a : b.Q ≤ L) (k : 0 ≤ K)
    (o : Cuts.Regular D) (q : ∀ i, Gross.Tree.Kinetic.Covariant D r.system i (Q i))
    (j : η ∈ Ioc (0 : ℝ) 1) (i : Fin 4) (u : 1 / η ^ 2 ≤ α i.castSucc.castSucc) :
    |α i.castSucc.castSucc * totalSquare (Q i) -
      (∫ z, diffusivity i z.2.2 ∂occupied D r.system i 0 10)| ≤
        totalPrice b S w Λ L K * η := by
  have f := Physical.positive_cap b a
  have s := sq_pos_of_pos j.1
  rw [one_div] at u
  have p := (inv_pos.mpr s).trans_le u
  have w₀ := (inv_le_comm₀ p s).mpr u
  refine (spatial_variance o (q i) (r.frequency i) p f (capForce_nonneg ε k i)
    (r.occupied_support o i) (ae_of_all _ (r.force_bound i)) j.1 j.2 w₀).trans ?_
  rw [(q i).toProcess.mass]
  apply mul_le_mul_of_nonneg_right _ j.1.le
  refine (mul_le_mul_of_nonneg_left (r.incoming_le o (q 2).toProcess i)
    (tracePrice_nonneg i f _)).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun j => |tracePrice j L (capForce ε K j) *
    entries b S w Λ j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

end Shift

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

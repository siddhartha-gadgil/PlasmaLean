/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftSharp

/-! # Upper and lower bounds for the mean square per thermal entrant -/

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

open Fast
variable {Y : ℝ → RelJump.Square}

def ceiling (i : Fin 4) (P M : ℝ) := 10 * (P ^ 3 * SI.light ^ 2) + tracePrice i P M

theorem upper_square (r : Physical d L hi α K) (a : b.Q ≤ L) (k : 0 ≤ K)
    (o : Cuts.Regular D) (q : Gross.Tree.Kinetic.Covariant D r.system i P)
    (u : 1 ≤ α i.castSucc.castSucc) :
    α i.castSucc.castSucc * totalSquare P ≤
      ceiling i L (capForce ε K i) * P.real univ := by
  have p := zero_lt_one.trans_le u
  have f := Physical.positive_cap b a
  have m := spatial_variance o q (r.frequency i) p f (capForce_nonneg ε k i)
    (r.occupied_support o i) (ae_of_all _ (r.force_bound i))
      zero_lt_one le_rfl (by simpa using inv_le_one_of_one_le₀ u)
  have z := diffusivity_le o q.toProcess f (r.occupied_support o i)
  unfold ceiling
  linarith only [(abs_le.mp m).2,z]

/-- The denominator is the mass of complete histories, including
interior births. No independence or identical lifetimes are assumed. -/
theorem Diffusive.normalized {r : Physical d L hi α K} (g : Diffusive r Y D C)
    (a : b.Q ≤ L) (k : 0 ≤ K) (o : Cuts.Regular D)
    (q : ∀ i, Gross.Tree.Kinetic.Covariant D r.system i (Q i))
    (i : Fin 4) (u : 1 ≤ α i.castSucc.castSucc)
    (j : 0 < Inventory.diffusion D Y i) (h : C ≤ Inventory.diffusion D Y i / 2) :
    0 < (Q i).real univ ∧
      α i.castSucc.castSucc * (totalSquare (Q i) / (Q i).real univ) ∈
        Icc (Inventory.diffusion D Y i / 2 / (|entries b S w Λ i| + 1))
          (ceiling i L (capForce ε K i)) := by
  have t := upper_square r a k o (q i) u
  have m : Inventory.diffusion D Y i / 2 ≤ α i.castSucc.castSucc * totalSquare (Q i) := by
    linarith only [(abs_le.mp (g Q q i)).1,h]
  have p : 0 < (Q i).real univ := by
    refine lt_of_le_of_ne measureReal_nonneg ?_
    intro e
    rw [← e, mul_zero] at t
    exact (half_pos j).not_ge (m.trans t)
  have l : (Q i).real univ ≤ |entries b S w Λ i| + 1 := by
    rw [(q i).toProcess.mass]
    exact (r.incoming_le o (q 2).toProcess i).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  rw [← mul_div_assoc]
  exact ⟨p,(div_le_div_of_nonneg_left (half_pos j).le p l).trans
    (div_le_div_of_nonneg_right m p.le),(div_le_iff₀ p).mpr t⟩

end Shift

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

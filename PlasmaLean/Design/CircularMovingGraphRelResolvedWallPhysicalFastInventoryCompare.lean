/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryDrop

/-! # Quantitative radial detector inequality -/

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

open Charged (slots)

variable {g : Species.Momentum → ℝ} {D Z : Species.Phase → ℝ}

/-- Control the error of radial detectors by the corrected phase error,
without taking an angular limit in the detector estimate. -/
theorem comparison (x : Zone v.a c 1) (e : ℝ) (V : Data) (α : Fin 6 → ℝ) (t : ℝ)
    (a : Z = spin x e V α t - radialSeed x e V)
    (h : MemLp Z 2 Species.ν)
    (p : Bound ((Mild.marked slots).indicator (D-Z)) η)
    (b : Radial g) (u : ∀ q, g (5,q) = 0) (l : MemLp g 2 Species.μ) :
    MemLp (Charged.moment D g) 2 volume ∧
      (∫ z, (Charged.moment D g z)^2) ≤ η^2 * ∫ p, g p^2 ∂Species.μ := by
  let A := (Mild.marked slots).indicator (D-Z)
  have m (x : Space) (p : Species.Momentum) :
      D (x,p)*g p = A (x,p)*g p + Z (x,p)*g p := by
    by_cases c : (x,p) ∈ Mild.marked slots
    · simp only [A,indicator_of_mem c,Pi.sub_apply]; ring
    have s : ¬ p.1 ≠ 5 := c
    have j : g p = 0 :=
      (congrArg (fun i => g (i,p.2)) (not_not.mp s)).trans (u _)
    rw [j]; ring
  have eq : Charged.moment D g =ᵐ[volume] Charged.moment A g := by
    filter_upwards [Onset.sections h, Onset.sections p.mem] with z i j
    have y := i.integrable_mul l
    have n : (∫ p, Z (z,p)*g p ∂Species.μ) = 0 := by
      rw [a] at y ⊢
      exact drop x e V α t z b y
    simp only [Charged.moment,m]
    calc
      _ = (∫ p, A (z,p)*g p ∂Species.μ) + (∫ p, Z (z,p)*g p ∂Species.μ) :=
        integral_add (j.integrable_mul l) y
      _ = _ := by rw [n,add_zero]
  obtain ⟨m₀,k⟩ := Charged.moment_bound p l
  exact ⟨m₀.ae_eq eq.symm,(integral_congr_ae (eq.pow_const 2)).trans_le k⟩

end Inventory
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

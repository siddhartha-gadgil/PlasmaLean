/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryTest
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryState

/-! # Unclipped cell readings including the prepared layer -/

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

theorem square {U : Cell} {B : ℝ} (k : Box B U) : MemLp (⇑U) 2 Species.μ := by
  apply (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mpr
  apply ((L1.integrable_coeFn U).mul_const B).mono'
    ((Lp.aestronglyMeasurable U).pow 2)
  filter_upwards [k] with p i
  rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_left i.2 i.1

def read (i : Fin 6) (g : Space → ℝ) (U : Cell) := ∫ p, U (i,p)*g p

theorem diff (i : Fin 6) {g : Space → ℝ} (c : Continuous g) {U V : Cell}
    (m : MemLp (⇑U) 2 Species.μ) (n : MemLp (⇑V) 2 Species.μ)
    (p : confined L U) (q : confined L V) :
    (∫ a, (U a - V a) * test L i g a ∂Species.μ) = read i g U - read i g V := by
  simp only [read,← read_test c i m p,← read_test c i n q,sub_mul]
  exact integral_sub (m.integrable_mul (test_mem c L i)) (n.integrable_mul (test_mem c L i))

end Inventory
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

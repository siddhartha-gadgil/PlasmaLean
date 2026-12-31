/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryProbe
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueMeter
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedReaction

/-! # Local fast-helium energy and the measured reaction -/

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

variable {P : Parameters} {U : Cell} {B R : ℝ}

def heat (R : ℝ) := test R 4 (shellK Collision.A)

theorem heat_mem (R : ℝ) : MemLp (heat R) 2 Species.μ :=
  test_mem (shellK_smooth Collision.positive.2.2.1).continuous R 4

def Reaches (P : Parameters) (L R : ℝ) : Prop :=
  L ≤ R ∧ ∀ U : Cell, ∀ᵐ z ∂Species.μ,
    z.2 ∉ closedBall (0:Space) R → net P U z = 0

theorem reaches (P : Parameters) (L : ℝ) : ∃ R, Reaches P L R := by
  obtain ⟨R,j⟩ := net_reach (p:=1) P
  exact ⟨max L R,le_max_left ..,j _ (le_max_right ..)⟩

theorem Reaches.agree (n : Reaches P L R) (a : Calibrated) (p : Packed P B L U) :
    (fun z => rawLaw a P U z * heat R z) =ᵐ[Species.μ]
      fun z => rawLaw a P U z * place 4 (shellK Collision.A) z := by
  have k := (physical_fuels P p.fuel le_rfl).net
  filter_upwards [n.2 U,p.support,k] with z j h i
  by_cases s : z.1 = 4
  · by_cases y : z.2 ∈ closedBall (0:Space) R
    · simp [heat,test,indicator,s,y,Rel.Kernel.Local.Reaction.place]
    have b := h fun m => y (closedBall_subset_closedBall n.1 m)
    simp only [rawLaw,←i,j y,b]
    norm_num [Rel.Kernel.Local.Reaction.place,s]
  simp [heat,test,indicator,s,Rel.Kernel.Local.Reaction.place]

theorem Reaches.balance (n : Reaches P L R) (a : Calibrated) (p : Packed P B L U) :
    Integrable (fun z => rawLaw a P U z * heat R z) Species.μ ∧
      (∫ z, rawLaw a P U z * heat R z ∂Species.μ) =
        Operation.produced a P U - Operation.deposit a U := by
  have q := Operation.slot_cont 4 (shellK_smooth Collision.positive.2.2.1).continuous
  refine ⟨((Operation.cover p).test a q).1.congr (n.agree a p).symm,?_⟩
  rw [integral_congr_ae (n.agree a p),Operation.slot,← Operation.alpha_kinetic a p]
  rfl

end Inventory
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxInventory

/-! # The exact six-species source conserves the charge appearing in Gauss' law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

variable {τ β c ε : ℝ} {d : Device τ β}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ)

theorem signed_census (t : ℝ) (z : Space) :
    r.input.state.charge t z =
      1.602176634e-19 * ∑ i, charges 1 i * census r i t z := by
  have j (i : Fin 4) :
      r.input.state.thermal.ρ i t z = census r i.castSucc.castSucc t z :=
    Operation.number r.certified.thermal i t z
  have y : r.input.state.fast t z = census r 4 t z := rfl
  rw [Cuts.State.charge,Cuts.Thermal.charge,j,j,j,j,y]
  change _ * (census r 0 t z + census r 1 t z - census r 2 t z +
    2 * (census r 3 t z + census r 4 t z)) = _
  norm_num [Fin.sum_univ_succ,charges]
  ring

theorem neutral_source (t : ℝ) (z : Space) :
    ∑ i, charges 1 i * gain r i t z = 0 := by
  have k : Planar.Kinetic.Packed P (P.A+10*N) L (Operation.restore r.cells t z) :=
    (Distributed.cells r).packed t (Spatial.back z)
  obtain ⟨j,u,h,f,m,_⟩ := Operation.counts d.a.p k
  norm_num [gain,Fin.sum_univ_succ,charges,j,u,h,f,m]
  ring

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

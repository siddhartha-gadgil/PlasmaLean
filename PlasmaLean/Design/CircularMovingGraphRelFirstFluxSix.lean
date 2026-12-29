/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxLaunchPiece
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionSix

/-! # All six nominal slots as matched capped kinetic equations -/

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
open Gross.Tree.Kinetic.Joint

/-- One measured force per species. Fast helium shares the helium
force and the neutron is neutral. -/
def slotForce (v : SI.System W) : Fin 6 → PhaseMoment.Field Space :=
  ![(v.u 0).A,(v.u 1).A,(v.u 2).A,(v.u 3).A,(v.u 3).A,0]

theorem thermal_slot (j : Fin 4) :
    Daughter (r.system.u j) d.a.p P r.cells j.castSucc.castSucc
      (slotForce r.system j.castSucc.castSucc) (α j.castSucc.castSucc) := by
  refine ⟨r.certified.thermal.density j,r.certified.thermal.source j,?_,?_,?_⟩
  · rw [r.system.velocity]
    fin_cases j <;> rfl
  · fin_cases j <;> rfl
  intro w p
  rw [r.system.scattering,r.certified.rate_eq]

theorem slot (p : ∀ j, 0 ≤ α j) (i : Fin 6) :
    ∃ u : Cuts.Capped (vessel d (SI.light*Λ)),
      Daughter u d.a.p P r.cells i (slotForce r.system i) (α i) := by
  obtain ⟨u,v,f,n⟩ := Device.daughter_equations r p
  fin_cases i
  · exact ⟨_,thermal_slot r 0⟩
  · exact ⟨_,thermal_slot r 1⟩
  · exact ⟨_,thermal_slot r 2⟩
  · exact ⟨_,thermal_slot r 3⟩
  · exact ⟨u,f⟩
  exact ⟨v,n⟩

theorem physical_speed {i : Fin 6} {u : Cuts.Capped W}
    (j : Daughter u d.a.p P r.cells i (slotForce r.system i) (α i)) (p : Space) :
    u.V p = SI.light • Profile.speedVector (masses i) p := by
  rw [j.velocity,restoreVelocity,Rel.Average.V,Collision.H,Profile.speedVector,shellK,add_sub_cancel]

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

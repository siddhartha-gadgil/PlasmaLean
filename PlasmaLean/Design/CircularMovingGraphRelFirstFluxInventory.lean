/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxSample

/-! # Number transfers for all six slots on the nominal clock -/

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

def census (i : Fin 6) (t : ℝ) (z : Space) :=
  10^20 * rawCount (Operation.restore r.cells t z) i

def gain (i : Fin 6) (t : ℝ) (z : Space) :=
  10^20 * ∫ p : Space, rawLaw d.a.p P (Operation.restore r.cells t z) (i,p)

theorem inventories {i : Fin 6} {u : Capped W}
    (h : Daughter u d.a.p P r.cells i (slotForce r.system i) (α i)) :
    u.moment (fun _ => 1) = census r i ∧ cellSource u (fun _ => 1) = gain r i := by
  constructor
  · funext t z
    simp only [Cuts.Capped.moment,PhaseMoment.mean,Cuts.part,one_mul,
      Operation.matches_integral (h.phase t z),integral_const_mul,census,rawCount]
    rfl
  funext t z
  have l (y : Space) : (0 : Space →L[ℝ] ℝ) y = 0 := rfl
  simp only [cellSource,PhaseMoment.mean,Cuts.forcing,one_mul,h.scattering,
    SI.lap_zero (h:=fun _ => 1) (fun _ _ _ => rfl),mul_zero,fderiv_const_apply,
    l,add_zero,zero_mul,
    Operation.matches_integral (h.source t z),integral_const_mul,gain]
  rfl

theorem counted (p : ∀ j, 0 ≤ α j) (i : Fin 6) :
    ∃ M J, Balance (vessel d (SI.light*Λ)) 10 M (census r i) (gain r i) J := by
  obtain ⟨u,h⟩ := slot r p i
  rw [← (inventories r h).1,← (inventories r h).2]
  obtain ⟨M,y⟩ := u.balance (h:=fun _ => 1) contDiff_const
  exact ⟨M,_,y⟩

theorem outflow_counts (p : ∀ j, 0 ≤ α j) (i : Fin 6) {k : ℝ}
    (q : 0 < k) (m : MeasurableSet D) (t : ℝ) :
    outflow r k D i (fun _ => 1) t =
      k^2 * exported D (census r i) (gain r i) (t/k) := by
  obtain ⟨u,h⟩ := slot r p i
  rw [outflow_eq r h q m,release,(inventories r h).1,(inventories r h).2]

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxNeutralSource

/-! # The inner, outer and exterior initial densities have no space charge -/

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

theorem initial_census (n : ∀ j, 0 ≤ α j) :
    ∀ᵐ z ∂volume, ∃ N : ℝ, ∀ i, census r i 0 z = N * (![(1:ℝ)/2,1/2,1,0,0,0] i) := by
  let I := firstBody d (SI.light*Λ)
  let O := secondBody d (SI.light*Λ)
  let m := ![(1:ℝ)/2,1/2,1,0,0,0]
  have a (i : Fin 6) : ∀ᵐ z ∂volume, SI.System.Split I O
      (census r i 0 z = 10^20*1*m i)
      (census r i 0 z = 10^20*0.9*m i)
      (census r i 0 z = 0) z := by
    obtain ⟨u,h⟩ := slot r n i
    have y := abundance_metered r (h.phase 0) (fun _ => 1) contDiff_const
    have e : (∫ _p, (1:ℝ) ∂initialLaw x i) = m i := by
      rw [integral_const,smul_eq_mul,mul_one]
      exact congrFun (initial_counts x) i
    simp only [(inventories r h).1,e] at y
    exact y
  filter_upwards [ae_all_iff.mpr a] with z hz
  by_cases i : z ∈ I
  · exact ⟨10^20*1,fun j => (hz j).first i⟩
  by_cases o : z ∈ O
  · exact ⟨10^20*0.9,fun j => (hz j).second o i⟩
  exact ⟨0,fun j => ((hz j).outside o).trans (zero_mul _).symm⟩

theorem no_charge (n : ∀ j, 0 ≤ α j) :
    ∀ᵐ z ∂volume, r.input.state.charge 0 z = 0 := by
  filter_upwards [initial_census r n] with z hz
  obtain ⟨M,m⟩ := hz
  rw [signed_census]
  norm_num [m,Fin.sum_univ_succ,charges]
  ring

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

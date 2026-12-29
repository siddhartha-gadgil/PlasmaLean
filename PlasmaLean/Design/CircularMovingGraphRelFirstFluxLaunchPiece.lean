/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxLaunchMoment
public import PlasmaLean.Design.CircularMovingGraphRelEveryInitial

/-! # Recovering both launch measures from the actual unperturbed pulse -/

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

/-- The unperturbed six-slot launch is stronger than the finite
list of moments controlled for near-launch perturbations. -/
theorem abundance_metered {i : Fin 6} {u : Capped W}
    (m : ∀ z, Spatial.Matches u.R i
      (fun a => 10^20 * r.cells 0 (Spatial.back z) a) (u.f 0 z)) :
    Abundance (firstBody d (SI.light*Λ)) (secondBody d (SI.light*Λ)) u (initialLaw x i) := by
  intro w k
  have l := r.run.initial_piece r.traces
  have sm : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero Spatial.light_pos.ne')
  filter_upwards [sm.ae l] with z h
  have first : Spatial.back z ∈ Dilation.back Λ ⁻¹' core d.v.R d.v.z ↔
      z ∈ firstBody d (SI.light*Λ) := by
    rw [mem_preimage,CompleteRun.scale_back]
    rfl
  have second : Spatial.back z ∈ Dilation.back Λ ⁻¹' core d.v.S d.v.w ↔
      z ∈ secondBody d (SI.light*Λ) := by
    rw [mem_preimage,CompleteRun.scale_back]
    rfl
  refine ⟨fun a => launch_inventory (m z) x (h.first (first.mpr a)) k.continuous.measurable,
    fun a b => ?_,fun a => launch_vacuum (m z) (h.outside (mt second.mp a)) w⟩
  rw [common x y]
  exact launch_inventory (m z) y (h.second (second.mpr a) (mt first.mp b)) k.continuous.measurable

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

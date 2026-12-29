/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptPhysical

/-! # The first Maxwell signal in joules per second -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

open MaxwellGroup Column
open scoped RealInnerProductSpace
namespace MeteredRun

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)

include wall in
/-- Electric energy and the squared change of the magnetic field in the
physical vessel, each with its energy coefficient. Both limits are taken
at a fixed winding, with no requirement of a uniform lower bound on the
time interval where the signal cannot yet reach the wall. -/
theorem first_wave_si (he : 0 < ε) (large : 1 ≤ Λ) :
    let D := Dilation.back (SI.light*Λ) ⁻¹' W
    let k := Distributed.jouleUnit * Prompt.coefficient v H Λ
    Tendsto (fun t => ε * (∫ z in D, ‖r.system.E t z‖ ^ 2) / 2 / t)
      (𝓝[>] 0) (𝓝 k) ∧
    Tendsto (fun t => (∫ z in D, ‖r.system.B t z - r.system.B 0 z‖ ^ 2) /
      (2 * permeability ε) / t) (𝓝[>] 0) (𝓝 k) := by
  intro D k
  have h := r.first_wave wall large
  have p := one_pos.trans_le large
  constructor
  · apply (h.1.const_mul Distributed.jouleUnit).congr'
    filter_upwards [early_support wall p] with t e
    dsimp only [D]
    rw [(r.energy_pair wall he p e.1 e.2).1]
    ring
  apply (h.2.const_mul Distributed.jouleUnit).congr'
  filter_upwards [early_support wall p] with t e
  dsimp only [D]
  rw [mul_comm (2:ℝ) (permeability ε),← div_div,
    (r.energy_pair wall he p e.1 e.2).2]
  ring


end MeteredRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

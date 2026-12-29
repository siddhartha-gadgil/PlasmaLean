/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptWindingEnergy

/-! # Magnetic energy funds the first electric signal -/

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
/-- The signed change of the full magnetic energy, including the coil
field, has the opposite slope to the electric energy. Their sum has
vanishing initial slope in the physical vessel. -/
theorem energy_transfer (he : 0 < ε) (large : 1 ≤ Λ) :
    let D := Dilation.back (SI.light*Λ) ⁻¹' W
    let B := fun t => (∫ z in D, ‖r.system.B t z‖^2 - ‖r.system.B 0 z‖^2) /
      (2 * permeability ε)
    let E := fun t => ε * (∫ z in D, ‖r.system.E t z‖^2) / 2
    Tendsto (fun t => B t / t) (𝓝[>] 0) (𝓝 (-(Distributed.jouleUnit * Prompt.coefficient v H Λ))) ∧
      Tendsto (fun t => (E t + B t)/t) (𝓝[>] 0) (𝓝 0) := by
  intro D B E
  have pl := one_pos.trans_le large
  obtain ⟨h,a⟩ := r.coil_cancels
  have z : Tendsto (fun t => (E t + B t)/t) (𝓝[>] 0) (𝓝 0) := by
    have j := ((r.no_work pl).const_mul Distributed.jouleUnit).div_const 2
    rw [mul_zero,zero_div] at j
    refine j.congr' ?_
    filter_upwards [early_support wall pl] with t k
    dsimp only [E,B,D]
    rw [mul_comm (2:ℝ) (permeability ε),← div_div,
      r.signed_magnetic wall he pl h k.1 k.2,(r.energy_pair wall he pl k.1 k.2).1,a t k.1]
    ring
  refine ⟨?_,z⟩
  have b := z.sub (r.first_wave_si wall he large).1
  rw [zero_sub] at b
  exact b.congr' (Eventually.of_forall fun t => by dsimp [D,E]; ring)


end MeteredRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

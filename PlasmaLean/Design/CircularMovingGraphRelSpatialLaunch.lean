/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialPassed
public import PlasmaLean.Design.CircularMovingGraphRelRetardedCompleteCoil

/-! # Matching the physical SI launch pressure on both sheets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial
open scoped RealInnerProductSpace
open Bath.Burn.Retain

/-- Magnetic permeability for fields in normalized units and pressures
in pascals. The physical permeability depends on the chosen permittivity. -/
def pulsePermeability := pressureUnit⁻¹

theorem pulsePermeability_pos : 0 < pulsePermeability := by
  norm_num [pulsePermeability,pressureUnit,Fusion.keV]

theorem physical_jump (he : 0 < ε) (X Y : Space) (P Q : ℝ)
    (e : (‖X‖^2-‖Y‖^2)*P = 2*pulsePermeability*Q) :
    (‖magneticUnit ε • X‖^2-‖magneticUnit ε • Y‖^2)*P = 2*permeability ε*Q := by
  have j : magneticUnit ε ^ 2 * pulsePermeability = permeability ε := by
    rw [(units he).2.1,pulsePermeability,mul_assoc,
      mul_inv_cancel₀ (by norm_num [pressureUnit,Fusion.keV]),mul_one]
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rw [← mul_sub,mul_assoc,e,← j]
  ring

/-- SI jump equations of the initial fields against the two calibrated
pressure tensors. No pressure balance is imposed at later times. -/
def LaunchJumps (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (ε : ℝ) : CoilRequirement := fun v H =>
  ∀ r : AnglePoint, ∀ X Y : Space,
    let p := Forms.torusMap v.R v.z r
    let q := Forms.torusMap v.S v.w r
    let h : (0:ℝ) ∈ Retain.I := by constructor <;> norm_num
    (‖magneticUnit ε • v.G p‖^2-‖magneticUnit ε • v.F p‖^2)*⟪X,Y⟫ =
      2*permeability ε*(x.pascalTensor h X Y-y.pascalTensor h X Y) ∧
    (‖magneticUnit ε • (H q+v.correction.Y q)‖^2-
      ‖magneticUnit ε • v.G q‖^2)*⟪X,Y⟫ = 2*permeability ε*y.pascalTensor h X Y

theorem launch_jumps (he : 0 < ε) (r : Reacting x y pulsePermeability v H) :
    LaunchJumps x y ε v H := by
  intro z X Y
  obtain ⟨j,k⟩ := r.1 0 (by constructor <;> norm_num) z X Y
  exact ⟨physical_jump he _ _ _ _ j,physical_jump he _ _ _ _ k⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

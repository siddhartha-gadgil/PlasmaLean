/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialCanonicalWall

/-! # Positive beta of the actual initial SI field -/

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

open Bath.Burn.Retain PlasmaLean.Contract



open Spatial Stress Forms

variable {Ω : Set Space} {P : Space → ℝ} {B : Space → Space} {L : ℝ}

/-- Rescale magnetic strength and permeability together to keep the
magnetic energy density and the volume beta unchanged. -/
theorem PositiveVolumeBeta.amplitude (h : PositiveVolumeBeta pulsePermeability Ω P B)
    (he : 0 < ε) :
    let d := magneticUnit ε
    PositiveVolumeBeta (Spatial.permeability ε) Ω P (d • B) ∧
    volumeBeta (Spatial.permeability ε) Ω P (d • B) = volumeBeta pulsePermeability Ω P B := by
  intro d
  have hd : 0 < d := magnetic_positive he
  have m : d^2 * pulsePermeability = Spatial.permeability ε := magnetic_match he
  have f : (fun x => ‖(d • B) x‖^2) = (fun x => d^2 * ‖B x‖^2) := by
    simp only [Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have z : (∫ x in Ω, ‖(d • B) x‖^2) = d^2 * (∫ x in Ω, ‖B x‖^2) := by
    rw [f,integral_const_mul]
  refine ⟨⟨m ▸ mul_pos (pow_pos hd 2) h.permeability,h.measurable,h.pressure_integrable,?_,
    h.pressure_pos,z.symm ▸ mul_pos (pow_pos hd 2) h.magnetic_pos⟩,?_⟩
  · rw [f]
    exact h.magnetic_integrable.const_mul _
  · unfold volumeBeta
    rw [z,← m]
    field_simp

/-- Both integrals are taken over the very preimage used by the sensors. -/
theorem PositiveVolumeBeta.physical (h : PositiveVolumeBeta pulsePermeability Ω P B)
    (he : 0 < ε) (pl : 0 < L) :
    let U := Dilation.back L ⁻¹' Ω
    let X := magneticUnit ε • (B ∘ Dilation.back L)
    PositiveVolumeBeta (Spatial.permeability ε) U (P ∘ Dilation.back L) X ∧
    volumeBeta (Spatial.permeability ε) U (P ∘ Dilation.back L) X =
      volumeBeta pulsePermeability Ω P B := by
  have k := h.dilate pl
  rw [congrFun (image_eq_preimage_of_inverse (inv_smul_smul₀ pl.ne')
    (smul_inv_smul₀ pl.ne')) Ω] at k
  obtain ⟨s,a⟩ := k.1.amplitude he
  exact ⟨s,a.trans k.2⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

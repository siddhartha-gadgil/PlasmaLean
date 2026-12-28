/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialThermal

/-! # Electromagnetic units for kinetic force, Gauss law and magnetic pressure -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
open Fields MeasureTheory Set Filter Topology Metric Column Sample FieldData
open GraphMetric GraphMetric.Cuts GraphMetric.Cuts.PhaseMoment Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime V)
open scoped ENNReal ContDiff RealInnerProductSpace
def electricUnit (ε : ℝ) := Real.sqrt (10^20 * Fusion.keV / ε)
def magneticUnit (ε : ℝ) := electricUnit ε / SI.light
def chargeUnit (ε : ℝ) := SI.light * 1.602176634e-19 * electricUnit ε / Fusion.keV
def permeability (ε : ℝ) := 1 / (ε * SI.light^2)
def pressureUnit : ℝ := 10^20 * Fusion.keV

theorem light_pos : 0 < SI.light := by norm_num [SI.light]
theorem electric_pos {ε : ℝ} (he : 0 < ε) : 0 < electricUnit ε := by
  unfold electricUnit Fusion.keV
  positivity
theorem charge_pos {ε : ℝ} (he : 0 < ε) : 0 < chargeUnit ε := by
  have p := electric_pos he
  unfold chargeUnit SI.light Fusion.keV
  positivity

theorem units {ε : ℝ} (he : 0 < ε) :
    ε * electricUnit ε ^ 2 = pressureUnit ∧
    magneticUnit ε ^ 2 = permeability ε * pressureUnit ∧
    electricUnit ε * chargeUnit ε / SI.light = 1.602176634e-19 * 10^20 / ε := by
  have a : electricUnit ε ^ 2 = 10^20 * Fusion.keV / ε :=
    Real.sq_sqrt (by unfold Fusion.keV; positivity)
  unfold pressureUnit magneticUnit permeability chargeUnit
  rw [div_pow,a]
  refine ⟨by field_simp,by field_simp,?_⟩
  rw [show electricUnit ε * (SI.light * 1.602176634e-19 * electricUnit ε / Fusion.keV) =
    SI.light * 1.602176634e-19 * electricUnit ε ^ 2 / Fusion.keV by ring,a]
  norm_num [SI.light,Fusion.keV]
  ring

theorem rest (i : Fin 4) : SI.rest i = masses i.castSucc.castSucc := by
  fin_cases i <;> rfl

theorem si_speed (i : Fin 4) (p : Space) :
    SI.speed i p = SI.light • V (masses i.castSucc.castSucc) p := by
  rw [SI.speed,rest]
  rfl

theorem acceleration (ε : ℝ) (i : Fin 4) (X Y p : Space) :
    SI.force (SI.charge i) i (electricUnit ε • X) (magneticUnit ε • Y) p =
      charges (chargeUnit ε) i.castSucc.castSucc •
        (X + cross (V (masses i.castSucc.castSucc) p) Y) := by
  have s : SI.light / Fusion.keV * SI.charge i * electricUnit ε =
      charges (chargeUnit ε) i.castSucc.castSucc := by
    fin_cases i <;> norm_num [SI.charge,chargeUnit,charges] <;> ring
  rw [SI.force,si_speed,← crossBilinear_apply,map_smul,map_smul,smul_apply,crossBilinear_apply,smul_smul,
    show magneticUnit ε * SI.light = electricUnit ε by
      exact div_mul_cancel₀ _ light_pos.ne',← smul_add,smul_smul,s]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial

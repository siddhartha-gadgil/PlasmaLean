/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialInitial

/-! # Magnetic units of the rescaled winding and of its Maxwell stress -/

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

open Spatial Stress Forms
open scoped RealInnerProductSpace

theorem magnetic_positive (he : 0 < ε) : 0 < magneticUnit ε :=
  div_pos (electric_pos he) light_pos

theorem magnetic_match (he : 0 < ε) : magneticUnit ε ^ 2 * pulsePermeability = permeability ε := by
  rw [(units he).2.1,pulsePermeability,mul_assoc,
    mul_inv_cancel₀ (by norm_num [pressureUnit,Fusion.keV]),mul_one]

namespace Amplitude

variable {μ d : ℝ}

/-- The Maxwell stress in pascals is invariant under the change of magnetic units. -/
theorem equilibrium {U : Set Space} {P : Space → ℝ} {B : Space → Space}
    (hd : 0 < d) (pm : 0 < μ) (h : Equilibrium U μ P B) :
    Equilibrium U (d^2*μ) P (d • B) := by
  constructor
  · intro φ c k s
    obtain ⟨a,b⟩ := h.1 φ c k s
    simp only [Pi.smul_apply,map_smul,integral_smul,b,smul_zero,and_true]
    exact a.smul d
  intro v
  have e (x : Space) : row (d^2*μ) (P x) v ((d • B) x) = row μ (P x) v (B x) := by
    simp only [row,Pi.smul_apply,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,
      sq_abs,smul_smul]
    congr 2 <;> field_simp
  simp_rw [e]
  exact h.2 v

theorem winding {N : ℕ} (m : Fin N → Mount) (ρ : ℝ) (amps : Fin N → ℝ) (d : ℝ) :
    totalCurrent m ρ (d • amps) = d • totalCurrent m ρ amps := by
  funext x
  simp only [Pi.smul_apply,totalCurrent,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Mount.volumeCurrent]
  split
  · simp only [Mount.current,Mount.density,smul_eq_mul,smul_smul,mul_div_assoc]
  · rw [smul_zero]

theorem incident (hd : 0 < d) (μ : ℝ) (J : Space → Space) :
    volumeField (d^2*μ) (d⁻¹ • J) = d • volumeField μ J := by
  funext x
  have a (y : Space) : currentKernel x y ((d⁻¹ • J) y) = d⁻¹ • currentKernel x y (J y) := by
    simp only [Pi.smul_apply,currentKernel]
    rw [smul_comm d⁻¹]
    simp [cross]
  simp only [volumeField,Pi.smul_apply]
  change (d^2*μ/(4*Real.pi)) • (∫ y, currentKernel x y ((d⁻¹ • J) y)) = _
  simp_rw [a]
  rw [integral_smul,smul_smul,smul_smul]
  congr 1
  field_simp

end Amplitude

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

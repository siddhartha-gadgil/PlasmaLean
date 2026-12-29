/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinInverseFinance

/-! # Allocation of all the single-electron power to measured field lines -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open GraphMetric GraphMetric.Cuts Mild.Pulse.Spatial

namespace Einstein

open Gyro Filter Topology

namespace Hue
open Dipole

variable {μ : Measure ℝ} {m M b : ℝ}

def scaled (μ : Measure ℝ) (b : ℝ) (k : ℝ) :=
  (lines μ k).map (b * ·)

theorem spectrum_eq (μ : Measure ℝ) (B : Space) :
    physical μ ‖B‖ = spectrum B (scaled μ ‖B‖) := by
  funext k
  rw [physical,Similarity.radiation,power,spectrum,spectrum,scaled,
    Measure.map_smul _ (by fun_prop),smul_smul,← ENNReal.ofReal_mul (sq_nonneg _),powerFactor,powerFactor,
    Radial.unit_norm]
  congr 2
  ring

theorem resonant (a : Observer μ) (p : 0 < b) :
    Fundamental (b^2) (scaled μ b) := by
  let e := MeasurableEquiv.mulLeft₀ b p.ne'
  constructor
  · intro k h
    have := a.fundamental.probability k h
    constructor
    rw [scaled,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,measure_univ]
  intro k h
  unfold scaled
  apply e.measurableEmbedding.ae_map_iff.mpr
  filter_upwards [a.fundamental.resonance k h] with ν hν
  obtain ⟨u,hu,v⟩ := hν
  refine ⟨u,hu,?_⟩
  rw [sqrt_one,mul_one] at v
  change b*ν*(mass+k-u) = _
  rw [mul_assoc,v,sqrt_sq p.le]
  ring

theorem range (h : b^2 ∈ Icc m M) (n : 0 ≤ b) :
    lowEdge m ≤ b * lowEdge 1 ∧ b * highEdge 1 ≤ highEdge M := by
  have l : √m ≤ b := (sqrt_le_iff.mpr ⟨n,h.1⟩)
  have u : b ≤ √M := le_sqrt_of_sq_le h.2
  have r := gyro_pos
  have z := doppler_pos
  unfold lowEdge highEdge
  rw [sqrt_one,mul_one,← mul_div_assoc,mul_comm b gyroHz,mul_left_comm b gyroHz,
    ← mul_assoc gyroHz b doppler]
  constructor <;> gcongr

end Hue

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

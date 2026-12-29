/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinSectorContrast

/-! # Scaling of the spectral Einstein law without a flat brightness assumption -/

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

/-!
Frequency is scaled by the field multiplier b and total emitted
power by b². This is the classical fixed-kinematics scaling used,
for example, by Katarzyński et al., A&A (2006), equations (1)–(6),
https://arxiv.org/abs/astro-ph/0602183. Power spectra may have
atoms. No flatness or positivity of the net heating is presumed.
-/

namespace Similarity

/-- Rescale frequency and brightness amplitude independently. -/
def light (b A : ℝ) (θ : ℝ → ℝ) (ν : ℝ) := A * θ (ν/b)

/-- Frequency dilated by b, total power multiplied by b². -/
def radiation (b : ℝ) (P : ℝ → Measure ℝ) (k : ℝ) :=
  ENNReal.ofReal (b^2) • Measure.map (b * ·) (P k)

variable {b : ℝ} (p : 0 < b) (P : ℝ → Measure ℝ) (θ : ℝ → ℝ) (A : ℝ)

include p

theorem energy : stock (light b A θ) = A * b^3 * stock θ := by
  have g (ν : ℝ) : modeDensity ν * light b A θ ν =
      (A*b^2) * (modeDensity (ν/b) * θ (ν/b)) := by
    unfold light modeDensity
    field_simp
  unfold stock
  simp_rw [g]
  rw [integral_const_mul,
    Measure.integral_comp_div (fun ν => modeDensity ν * θ ν) b,abs_of_pos p,smul_eq_mul]
  ring

theorem overlap (k : ℝ) :
    (∫ ν, light b A θ ν ∂radiation b P k) = A*b^2*(∫ ν, θ ν ∂P k) := by
  let e := MeasurableEquiv.mulLeft₀ b p.ne'
  rw [radiation,integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  change b^2 * (∫ ν, light b A θ ν ∂Measure.map e (P k)) = _
  rw [integral_map_equiv]
  have g (ν : ℝ) : light b A θ (e ν) = A*θ ν := by
    change A*θ (b*ν/b) = _
    rw [mul_div_cancel_left₀ _ p.ne']
  simp_rw [g]
  rw [integral_const_mul]
  ring

theorem single (k : ℝ) :
    heating mass (radiation b P) (light b A θ) k = A*b^2*heating mass P θ k := by
  have e (y : ℝ) : states mass y * (∫ ν, light b A θ ν ∂radiation b P y) =
      A*b^2 * (states mass y * ∫ ν, θ ν ∂P y) := by
    rw [overlap p]
    ring
  unfold heating
  simp_rw [e]
  rw [deriv_const_mul_field (v:=fun y => states mass y * ∫ ν, θ ν ∂P y)]
  ring

theorem returned (μ : Measure Space) :
    returnPower (radiation b P) (light b A θ) μ = A*b^2*returnPower P θ μ := by
  unfold returnPower
  simp_rw [single p]
  rw [integral_const_mul]
  ring

/-- The return coefficient now depends on the entire spectral
shape through the Einstein functional. At fixed normalized spectra
and particle population it scales inversely with the field. -/
theorem coefficient (μ : Measure Space) (n : 0 < stock θ) :
    returnPower (radiation b P) (light b A θ) μ =
      (returnPower P θ μ / stock θ) / b * stock (light b A θ) := by
  rw [returned p,energy p]
  field_simp

end Similarity

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

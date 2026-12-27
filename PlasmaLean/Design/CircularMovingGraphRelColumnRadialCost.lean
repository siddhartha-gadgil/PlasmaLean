/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonicDrift
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeightIntegral
public import PlasmaLean.Design.CircularMovingGraphRelColumnRadialSlope

/-! # Uniform radial mass and inner cutoff cost -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

namespace Radial
open Change.Harmonic
open AngleTest

variable {ε P h : ℝ} {u : ℝ → ℝ}

def outer (P : ℝ) := surface * (1 + log (1 + (3*P)^2)/2 + (3*P)^2/2)

def portion (s : ℝ) (u : ℝ → ℝ) : Space → ℝ :=
  (ball (0:Space) (3*s)).indicator (fun p => u ‖p‖)

structure Cost (ε P : ℝ) (u : ℝ → ℝ) : Prop where
  profile : Change.Harmonic.Profile u
  pos : ∀ r, 0 ≤ r → 0 ≤ u r
  major : ∀ r, 0 ≤ r → u r ≤ (ε^2)⁻¹ * (1/r)
  fin : ∀ s, Integrable (portion s u)
  total : (∫ x, portion P u x) ≤ outer P * (1+log (1/ε))

theorem outer_nonneg (P : ℝ) : 0 ≤ outer P := by
  have t := log_nonneg (show 1 ≤ 1 + (3*P)^2 by linarith [sq_nonneg (3*P)])
  apply mul_nonneg surface_nonneg
  positivity

theorem singular_cost (pe : 0 < ε) (le : ε ≤ 1) (p : 0 < P) : Cost ε P (singular ε) := by
  refine ⟨inverse_profile _,fun r t => div_nonneg (Compensated.wp ε r) t,?_,?_,?_⟩
  · intro r hr
    rw [singular,mul_one_div]
    exact div_le_div_of_nonneg_right (inv_anti₀ (by positivity)
      (show ε^2 ≤ ε^2+r^2 by linarith [sq_nonneg r])) hr
  · exact fun s => (cost_integrable pe (3*s)).integrable_indicator measurableSet_ball
  rw [portion,integral_indicator measurableSet_ball]
  refine (cost_mass pe le (show 0 ≤ 3*P by positivity)).trans ?_
  have g := log_nonneg ((one_le_div pe).mpr le)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity)) surface_nonneg) (by positivity)

theorem floor_cost (pe : 0 < ε) (le : ε ≤ 1) (p : 0 < P) : Cost ε P (fun r => r⁻¹) := by
  refine ⟨floor_profile,fun _ t => inv_nonneg.mpr t,?_,?_,?_⟩
  · intro r hr
    rw [one_div]
    exact le_mul_of_one_le_left (by positivity) ((one_le_inv₀ (by positivity)).mpr (by nlinarith))
  · intro s
    simpa only [portion,one_div] using
      (floor_integrable (3*s)).integrable_indicator measurableSet_ball
  rw [portion,integral_indicator measurableSet_ball]
  simp_rw [← one_div]
  rw [floor_mass (show 0 ≤ 3*P by positivity)]
  have g := log_nonneg ((one_le_div pe).mpr le)
  have t := log_nonneg (show 1 ≤ 1 + (3*P)^2 by linarith [sq_nonneg (3*P)])
  exact (mul_le_mul_of_nonneg_left (show (3*P)^2/2 ≤ 1 + log (1 + (3*P)^2)/2 + (3*P)^2/2 by
    linarith) surface_nonneg).trans (le_mul_of_one_le_right (outer_nonneg _) (by linarith))

theorem small (d : Cost ε P u) (pe : 0 < ε) (l : 0 < h) (a : h ≤ ε^2) :
    h⁻¹ * (∫ x, portion h u x) ≤ surface * (9/2) := by
  have m := (floor_integrable (3*h)).integrable_indicator measurableSet_ball
  have r : (∫ x, portion h u x) ≤ (ε^2)⁻¹ * (∫ x in ball (0:Space) (3*h), 1/‖x‖) := by
    rw [← integral_indicator measurableSet_ball,← integral_const_mul]
    apply integral_mono (d.fin h) (m.const_mul _)
    intro x
    by_cases t : x ∈ ball (0:Space) (3*h)
    · simpa only [portion,indicator_of_mem t] using d.major _ (norm_nonneg x)
    simp [portion,t]
  apply (mul_le_mul_of_nonneg_left r (inv_nonneg.mpr l.le)).trans
  rw [floor_mass (show 0 ≤ 3*h by positivity)]
  have k := mul_le_mul_of_nonneg_left a surface_nonneg
  field_simp
  linarith

end Radial
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change

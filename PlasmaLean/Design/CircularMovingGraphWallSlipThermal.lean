/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallTaylorRest

/-! # Adiabatic energy under a relative plasma motion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace

namespace WallPath

/-- Filled-in quadratic remainder of the one-variable adiabatic law. -/
def thermalSlope (γ : ℝ) : ℝ → ℝ :=
  Function.update (fun z : ℝ => (((1 + z) ^ (1 - γ) - 1) / (γ - 1) + z) / z ^ 2)
    0 (γ / 2)

/-- The slope is continuous even when the volume change vanishes. -/
private theorem thermalSlope_cont {γ z : ℝ} (hg : 1 < γ) (hz : 0 < 1 + z) :
    ContinuousAt (thermalSlope γ) z := by
  by_cases he : z = 0
  · subst z
    apply continuousAt_update_same.mpr
    have d := (hasDerivAt_id' (0 : ℝ)).const_add 1
    simpa [add_sub_cancel_left] using
      adiabatic hg 1 (J := fun t => 1 + t) (by simp) d
  have c : ContinuousAt (fun z : ℝ => (1 + z) ^ (1 - γ)) z :=
    (continuousAt_const.add continuousAt_id).rpow_const (Or.inl hz.ne')
  have h : ContinuousAt (fun z : ℝ =>
      (((1 + z) ^ (1 - γ) - 1) / (γ - 1) + z) / z ^ 2) z :=
    (((c.sub continuousAt_const).div_const _).add continuousAt_id).div
      (continuousAt_id.pow 2) (pow_ne_zero 2 he)
  refine h.congr ?_
  filter_upwards [eventually_ne_nhds he] with t ht
  rw [thermalSlope, Function.update_of_ne ht]

/-- No division by the volume increment is needed in the exact identity. -/
private theorem thermalSlope_exact (γ z : ℝ) :
    ((1 + z) ^ (1 - γ) - 1) / (γ - 1) + z = z ^ 2 * thermalSlope γ z := by
  by_cases he : z = 0
  · simp [he]
  rw [thermalSlope, Function.update_of_ne he, mul_div_cancel₀ _ (pow_ne_zero 2 he)]

/-- Adiabatic remainder for determinant 1 + r*d and relative mass 1 + r*h.
The ratio of determinant to mass is the specific volume. -/
def slipThermal (p γ r d h : ℝ) : ℝ :=
  2 * p * ((d - h) ^ 2 / (1 + r * h) * thermalSlope γ (r * (d - h) / (1 + r * h)) -
    d ^ 2 * thermalSlope γ (r * d))

/-- The second-order density correction includes the mixed compression term. -/
theorem slipThermal_zero (p γ d h : ℝ) :
    slipThermal p γ 0 d h = γ * p * (h ^ 2 - 2 * h * d) := by
  simp [slipThermal, thermalSlope]
  ring

/-- Rewrite the corrected specific volume as one plus its exact increment. -/
private theorem slip_ratio {r d h : ℝ} (hm : 0 < 1 + r * h) :
    1 + r * (d - h) / (1 + r * h) = (1 + r * d) / (1 + r * h) := by
  field_simp
  ring

/-- The pressure difference splits into a linear mass term and a continuous remainder. -/
theorem slipThermal_exact {γ r d h j : ℝ} (p : ℝ) (hg : 1 < γ)
    (hj : 0 < j) (hm : 0 < 1 + r * h) (ej : j = 1 + r * d) :
    2 * p * j ^ (1 - γ) * (1 + r * h) ^ γ / (γ - 1) -
      2 * p * j ^ (1 - γ) / (γ - 1) =
    2 * γ * p * r / (γ - 1) * h + r ^ 2 * slipThermal p γ r d h := by
  subst j
  have g : 0 < γ - 1 := sub_pos.mpr hg
  have hq : (1 + r * h) * ((1 + r * d) / (1 + r * h)) ^ (1 - γ) =
      (1 + r * d) ^ (1 - γ) * (1 + r * h) ^ γ := by
    rw [Real.div_rpow hj.le hm.le, Real.rpow_sub hm, Real.rpow_one, div_div_eq_mul_div]
    field_simp
  have a := thermalSlope_exact γ (r * (d - h) / (1 + r * h))
  rw [slip_ratio hm] at a
  have b := thermalSlope_exact γ (r * d)
  have eq : r ^ 2 * slipThermal p γ r d h =
      2 * p * ((1 + r * h) * ((((1 + r * d) / (1 + r * h)) ^ (1 - γ) - 1) /
        (γ - 1) + r * (d - h) / (1 + r * h)) -
        (((1 + r * d) ^ (1 - γ) - 1) / (γ - 1) + r * d)) := by
    rw [a, b, slipThermal]
    field_simp
  rw [eq, mul_assoc (2 * p), ← hq]
  field_simp
  ring

/-- Continuity of the normalized adiabatic correction at every positive
determinant and relative density, including the undeformed state. -/
theorem slipThermal_cont {E : Type*} [TopologicalSpace E] {S : Set E}
    {γ : ℝ} (p : ℝ) (hg : 1 < γ) {r d h : E → ℝ}
    (cr : ContinuousOn r S) (cd : ContinuousOn d S) (ch : ContinuousOn h S)
    (pj : ∀ x ∈ S, 0 < 1 + r x * d x) (pm : ∀ x ∈ S, 0 < 1 + r x * h x) :
    ContinuousOn (fun x => slipThermal p γ (r x) (d x) (h x)) S := by
  have cm := (continuousOn_const (c := (1 : ℝ))).add (cr.mul ch)
  have nz := fun x hx => (pm x hx).ne'
  have ca := (cr.mul (cd.sub ch)).div cm nz
  have c1 : ContinuousOn (fun x => thermalSlope γ (r x * (d x - h x) / (1 + r x * h x))) S := by
    intro x hx
    have pos : 0 < 1 + r x * (d x - h x) / (1 + r x * h x) := by
      rw [slip_ratio (pm x hx)]
      exact div_pos (pj x hx) (pm x hx)
    exact (thermalSlope_cont hg pos).comp_continuousWithinAt
      (f := fun x => r x * (d x - h x) / (1 + r x * h x)) (ca x hx)
  have c2 : ContinuousOn (fun x => thermalSlope γ (r x * d x)) S := fun x hx =>
    (thermalSlope_cont hg (pj x hx)).comp_continuousWithinAt
      (f := fun x => r x * d x) ((cr.mul cd) x hx)
  exact continuousOn_const.mul
    (((((cd.sub ch).pow 2).div cm nz).mul c1).sub ((cd.pow 2).mul c2))

end WallPath
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

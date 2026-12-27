/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphTransverse
public import PlasmaLean.Design.CircularMovingGraphPlanarEssential

/-! # Lateral flux on a backward light cone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Lateral
open Metric Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

def radius (δ : ℝ) (x y : Space) := √(δ+‖y-x‖^2)

theorem radius_ge {δ : ℝ} (p : 0 < δ) (x y) : ‖y-x‖ ≤ radius δ x y :=
  le_sqrt_of_sq_le (by linarith)

theorem radius_smooth {δ : ℝ} (p : 0 < δ) (x) :
    ContDiff ℝ ∞ (radius δ x) :=
  (contDiff_const.add ((contDiff_id.sub contDiff_const).norm_sq ℝ)).sqrt
    (fun y => show δ+‖y-x‖^2 ≠ 0 by positivity)

theorem radius_slope {δ : ℝ} (p : 0 < δ) (x y) :
    ‖fderiv ℝ (radius δ x) y‖ ≤ 1 := by
  have h := ((((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).norm_sq.const_add δ).sqrt
    (by dsimp; positivity))
  simp only [id_eq] at h
  unfold radius
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_id,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ 1/(2*√(δ+‖y-x‖^2)) by positivity)]
  rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one,two_smul]
  have hx : ‖y-x‖ ≤ √(δ+‖y-x‖^2) := radius_ge p x y
  exact (norm_add_le _ _).trans (by rw [innerSL_apply_norm]; linarith)

def tail (T : ℝ) (ψ : ℝ → ℝ) (u : ℝ) := ∫ t in u..T, ψ t

theorem tail_deriv {ψ : ℝ → ℝ} (c : Continuous ψ) (T u : ℝ) :
    HasDerivAt (tail T ψ) (-ψ u) u :=
  intervalIntegral.integral_hasDerivAt_left (c.intervalIntegrable u T)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

theorem tail_zero {T u : ℝ} {ψ : ℝ → ℝ} (z : ∀ t, T ≤ t → ψ t = 0) (le : T ≤ u) :
    tail T ψ u = 0 := by
  unfold tail
  rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le le,
    setIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0)
      (fun t ht => z t ht.1.le)]
  simp

theorem tail_bounds {T : ℝ} {ψ : ℝ → ℝ} (j : Integrable ψ)
    (p : ∀ t, 0 ≤ ψ t) (z : ∀ t, T ≤ t → ψ t = 0) (u : ℝ) :
    tail T ψ u ∈ Icc 0 (∫ t, ψ t) := by
  rcases le_total u T with h|h
  · unfold tail
    rw [intervalIntegral.integral_of_le h]
    exact ⟨integral_nonneg p,setIntegral_le_integral j (ae_of_all _ p)⟩
  rw [tail_zero z h]
  exact left_mem_Icc.mpr (integral_nonneg p)

end PlasmaLean.Circular.Construction.Flow.Persist.Lateral

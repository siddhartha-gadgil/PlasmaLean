/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingRealRecovery
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Continuous Fourier synthesis from normalized Hilbert coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open CurvedFace

open CoilControl.SmoothBoundary

open scoped ContDiff


open Frequency CoilControl PhaseData


namespace Frequency



/-- Normalized scalar Fourier coordinates on a single angular torus. -/
abbrev ScalarModes := lp (fun _ : FaceMode => ℝ) 2

/-- The unweighted coefficient in a scale of order s. -/
def amplitude (s : ℕ) : ScalarModes →ₗ[ℝ] (FaceMode → ℝ) where
  toFun x k := x k / R k 0 ^ s
  map_add' x y := by funext k; exact add_div _ _ _
  map_smul' c x := by
    funext k
    change c * x k / R k 0 ^ s = c * (x k / R k 0 ^ s)
    rw [mul_div_assoc]

/-- Uniform summable majorant on the two-dimensional lattice. -/
theorem tail_summable : Summable (fun k : FaceMode => 1 / R k 0 ^ 4) := by
  obtain ⟨C,_,b⟩ := sum_bound
  refine summable_of_sum_le (c := C) (fun k => by positivity) ?_
  intro S
  simpa only [symm 0] using b 0 S

/-- Each complex mode is bounded using its opposite real coordinates. -/
theorem coeff_bound (s : ℕ) (x : ScalarModes) (k : FaceMode) :
    ‖realCoeff (amplitude s x) k‖ ≤ 2 * ‖x‖ / R k 0 ^ s := by
  have h (j : FaceMode) : ‖x j‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by norm_num) x j
  have pos := zero_lt_one.trans_le (one_le k 0)
  have e : R (-k) 0 = R k 0 := by simp [R]
  have ha : |x k| ≤ ‖x‖ := h k
  have hb : |x (-k)| ≤ ‖x‖ := h (-k)
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm,Complex.normSq_apply,realCoeff_apply]
  simp only [amplitude,LinearMap.coe_mk,AddHom.coe_mk,e]
  field_simp
  nlinarith [sq_le_sq.mpr (ha.trans (le_abs_self _)),sq_le_sq.mpr (hb.trans (le_abs_self _))]

variable {s : ℕ}

/-- One term of the complex Fourier series. -/
def harmonicTerm (s : ℕ) (x : ScalarModes) (k : FaceMode) (q : Plane) :=
  realCoeff (amplitude s x) k * faceWave k q

/-- The majorant is uniform over the angular plane. -/
theorem harmonicTerm_bound (hs : 4 ≤ s) (x : ScalarModes) (k : FaceMode) (q : Plane) :
    ‖harmonicTerm s x k q‖ ≤ 2 * ‖x‖ * (1 / R k 0 ^ 4) := by
  rw [harmonicTerm,norm_mul,faceWave_norm,mul_one,← div_eq_mul_one_div]
  exact (coeff_bound s x k).trans (div_le_div_of_nonneg_left (by positivity)
    (pow_pos (zero_lt_one.trans_le (one_le k 0)) _) (pow_le_pow_right₀ (one_le k 0) hs))

/-- Absolute convergence in the trace regularity range. -/
theorem harmonicTerm_sum (hs : 4 ≤ s) (x : ScalarModes) (q : Plane) :
    Summable (fun k => harmonicTerm s x k q) :=
  (tail_summable.mul_left (2 * ‖x‖)).of_norm_bounded (fun k => harmonicTerm_bound hs x k q)

/-- Synthesize the real trace at an angular point. -/
def synthesis (s : ℕ) (x : ScalarModes) (q : Plane) :=
  (∑' k, harmonicTerm s x k q).re

/-- Uniform convergence gives continuous values, including at the seams. -/
theorem synthesis_continuous (hs : 4 ≤ s) (x : ScalarModes) :
    Continuous (synthesis s x) :=
  Complex.continuous_re.comp (continuous_tsum
    (fun k => continuous_const.mul (faceWave_diff k).continuous)
    (tail_summable.mul_left (2 * ‖x‖)) (harmonicTerm_bound hs x))

/-- The coefficients use integer frequencies in both angles. -/
theorem synthesis_periodic (x : ScalarModes) : Periodic (synthesis s x) := by
  constructor <;> intro u v <;>
    simp [synthesis,harmonicTerm,faceWave,embedPoint,wave_a,wave_u]

/-- Evaluation is bounded in the normalized sequence norm. -/
def evaluate (hs : 4 ≤ s) (q : Plane) : ScalarModes →L[ℝ] ℝ := by
  let f : ScalarModes →ₗ[ℝ] ℂ :=
    { toFun := fun x => ∑' k, harmonicTerm s x k q
      map_add' := fun x y => by
        rw [← (harmonicTerm_sum hs x q).tsum_add (harmonicTerm_sum hs y q)]
        simp only [harmonicTerm,map_add,Pi.add_apply,add_mul]
      map_smul' := fun c x => by
        simp only [harmonicTerm,map_smul,Pi.smul_apply,smul_mul_assoc,RingHom.id_apply]
        exact (harmonicTerm_sum hs x q).tsum_const_smul c }
  refine Complex.reCLM.comp (f.mkContinuous (2 * ∑' k : FaceMode, 1 / R k 0 ^ 4) ?_)
  intro x
  have e := norm_tsum_le_tsum_norm (harmonicTerm_sum hs x q).norm
  apply e.trans
  apply le_trans ((harmonicTerm_sum hs x q).norm.tsum_le_tsum
    (fun k => harmonicTerm_bound hs x k q) (tail_summable.mul_left (2 * ‖x‖)))
  rw [tsum_mul_left,mul_right_comm]

/-- Evaluation agrees definitionally with the pointwise series. -/
theorem evaluate_apply (hs : 4 ≤ s) (q : Plane) (x : ScalarModes) :
    evaluate hs q x = synthesis s x q := rfl

end Frequency
end PlasmaLean.Circular.Construction.Flow.Persist

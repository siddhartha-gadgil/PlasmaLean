/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import PlasmaLean.Design.CircularMovingSynthesis
public import PlasmaLean.Design.CircularMovingWaveBounds

/-! # Classical regularity of the sequence-space traces -/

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




/-- Four powers of spare decay suffice for uniform summation of derivatives. -/
theorem synthesis_smooth {s m : ℕ} (hs : m + 4 ≤ s) (x : ScalarModes) :
    ContDiff ℝ m (synthesis s x) := by
  let v := fun (_ : ℕ) (k : FaceMode) => 2 * ‖x‖ * (1 / R k 0 ^ 4)
  have hf (k : FaceMode) : ContDiff ℝ m (harmonicTerm s x k) :=
    contDiff_const.mul (faceWave_smooth k)
  refine Complex.reCLM.contDiff.comp (contDiff_tsum (v := v) hf
    (fun _ _ => tail_summable.mul_left (2 * ‖x‖)) ?_)
  intro n k q hn
  have h : n ≤ m := by exact_mod_cast hn
  have r := zero_lt_one.trans_le (one_le k 0)
  apply (faceWave_mul_bound (realCoeff (amplitude s x) k) k n q).trans
  apply (mul_le_mul_of_nonneg_right (coeff_bound s x k) (pow_nonneg r.le n)).trans
  unfold v
  rw [← div_eq_mul_one_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),
    mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le k 0) (by omega)) (by positivity)

end Frequency
end PlasmaLean.Circular.Construction.Flow.Persist

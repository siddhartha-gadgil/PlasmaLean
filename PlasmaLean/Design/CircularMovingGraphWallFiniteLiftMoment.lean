/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFamily
public import PlasmaLean.Design.CircularMovingComplexLoads
public import PlasmaLean.Design.CircularMovingGraphLoadMass
public import PlasmaLean.Design.CircularMovingGraphExtension

/-! # Absolute Fourier moments for graph labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace FiniteLift


/-- Angular Fourier size, with the unnormalized frequencies used by the
equilibrium construction. The series is finite under `Regular` for n ≤ 7. -/
def size (n : ℕ) (f : Label) : ℝ :=
  ∑' k, Frequency.R k 0 ^ n * ‖loadCoeff f k‖

structure Regular (f : Label) : Prop where
  continuous : Continuous f
  periodic : Periodic f
  high : Summable (fun k => Frequency.R k 0 ^ 7 * ‖loadCoeff f k‖)

variable {f : Label} {m n : ℕ}

theorem regular_of_smooth (c : ContDiff ℝ ∞ f) (p : Periodic f) : Regular f :=
  ⟨c.continuous,p,loadCoeff_summable 7 c p⟩

theorem positive (k : FaceMode) : 0 < Frequency.R k 0 := zero_lt_one.trans_le (one_le k 0)

theorem summand_nonneg (n : ℕ) (f : Label) (k : FaceMode) :
    0 ≤ Frequency.R k 0 ^ n * ‖loadCoeff f k‖ :=
  mul_nonneg (pow_nonneg (positive k).le _) (norm_nonneg _)

theorem size_nonneg (n : ℕ) (f : Label) : 0 ≤ size n f := tsum_nonneg (summand_nonneg n f)

theorem summand_le (h : m ≤ n) (f : Label) (k : FaceMode) :
    Frequency.R k 0 ^ m * ‖loadCoeff f k‖ ≤ Frequency.R k 0 ^ n * ‖loadCoeff f k‖ :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le k 0) h) (norm_nonneg _)

theorem Regular.summable (u : Regular f) (h : n ≤ 7) :
    Summable (fun k => Frequency.R k 0 ^ n * ‖loadCoeff f k‖) :=
  u.high.of_nonneg_of_le (summand_nonneg n f) (summand_le h f)

theorem Regular.mono (u : Regular f) (l : m ≤ n) (h : n ≤ 7) :
    size m f ≤ size n f :=
  (u.summable (l.trans h)).tsum_le_tsum (summand_le l f) (u.summable h)

theorem Regular.coeff (u : Regular f) (h : n ≤ 7) (k : FaceMode) :
    Frequency.R k 0 ^ n * ‖loadCoeff f k‖ ≤ size n f :=
  (u.summable h).le_tsum k (fun _ _ => summand_nonneg ..)

/-- Joint C² synthesis is available at the lower, sixth order. -/
theorem Regular.represent (u : Regular f) :
    ∃ x : ScalarModes, synthesis 6 x = f := by
  apply (synthesis_iff_complex (by norm_num : 4 ≤ 6) u.continuous u.periodic).mpr
  refine ((u.summable (by norm_num : 6 ≤ 7)).mul_left (size 6 f)).of_nonneg_of_le
    (fun _ => sq_nonneg _) ?_
  intro k
  rw [sq]
  exact mul_le_mul_of_nonneg_right (u.coeff (by norm_num : 6 ≤ 7) k)
    (summand_nonneg _ _ _)

theorem Regular.smooth (u : Regular f) : ContDiff ℝ 2 f := by
  obtain ⟨x,rfl⟩ := u.represent
  exact (synthesis_joint (m:=2) (s:=6) (by norm_num)).comp
    (show ContDiff ℝ 2 (fun q : Plane => (x,q)) by fun_prop)


end FiniteLift
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

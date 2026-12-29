/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReducedSplit

/-! # Product coefficients for a smooth change of density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Reduced

open Material WallVacuum FiniteLift

open scoped ComplexConjugate
variable {a w : Label}

theorem product_coeff (u : FiniteLift.Regular a) (c : Continuous w)
    {B : ℝ} (b : ∀ q, ‖w q‖ ≤ B) (k : FaceMode) :
    HasSum (fun j => loadCoeff a j * loadCoeff w (k-j)) (loadCoeff (a*w) k) := by
  let G (j : FaceMode) (q : Plane) :=
    loadCoeff a j * faceWave j q * w q * conj (faceWave k q)
  have cg (j) : Continuous (G j) :=
    ((continuous_const.mul (faceWave_diff j).continuous).mul
      (Complex.continuous_ofReal.comp c)).mul (faceWave_diff k).continuous.star
  have sa : Summable (fun j => ‖loadCoeff a j‖) := by
    simpa using u.summable (by norm_num : 0 ≤ 7)
  have t (j q) : ‖G j q‖ ≤ ‖loadCoeff a j‖ * B := by
    simp only [G,norm_mul,Complex.norm_conj,Complex.norm_real,faceWave_norm,mul_one]
    exact mul_le_mul_of_nonneg_left (b q) (norm_nonneg _)
  have s : Summable (fun j => loadCoeff a j * loadCoeff w (k-j)) := by
    refine (sa.mul_right (√(Load.traceMass w))).of_norm_bounded fun j => ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le ?_) (norm_nonneg _)
    rw [← (Load.trace_sum c).tsum_eq]
    exact (Load.trace_sum c).summable.le_tsum _ (fun _ _ => sq_nonneg _)
  have eq (j) : G j = fun q =>
      loadCoeff a j * ((w q:ℂ) * conj (faceWave (k-j) q)) := by
    funext q
    unfold G
    rw [←faceWave_neg (k-j),neg_sub,←faceWave_sub]
    ring
  have prod (q) : ∑' j, G j q = ((a*w) q:ℂ) * conj (faceWave k q) := by
    simpa only [Pi.mul_apply,Complex.ofReal_mul] using
      (((u.series q).mul_right (w q:ℂ)).mul_right (conj (faceWave k q))).tsum_eq
  have r := faceMean_series cg (sa.mul_right B) t
  simp_rw [prod,eq,faceMean_mul] at r
  rw [show loadCoeff (a*w) k = ∑' j, loadCoeff a j * loadCoeff w (k-j) from r]
  exact s.hasSum

end Reduced
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Nearby
public import PlasmaLean.Design.CircularMovingGraphNormalOrder
import TauCeti.Analysis.Sobolev.W1p.LevelSet

/-! # Exact forms with vanishing bulk cost and a fixed normal trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal


namespace Thin
variable {d : Space → ℝ} {U : Set Space}
def flatten (n : ℕ) (t : ℝ) : ℝ := arctan (((n:ℝ)+1)*t) / ((n:ℝ)+1)
def factor (n : ℕ) (t : ℝ) : ℝ := 1 / (1 + (((n:ℝ)+1)*t)^2)

theorem smooth (n : ℕ) : ContDiff ℝ 2 (flatten n) :=
  (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id)).div_const _

theorem derivative (n : ℕ) (t : ℝ) :
    HasDerivAt (flatten n) (factor n t) t := by
  have h := ((hasDerivAt_id' t).const_mul ((n:ℝ)+1)).arctan.div_const ((n:ℝ)+1)
  rw [mul_one,mul_div_cancel_right₀ _ (by positivity : (n:ℝ)+1 ≠ 0)] at h
  exact h

theorem grad (c : ContDiff ℝ 2 d) (n : ℕ) (x : Space) :
    gradient (flatten n ∘ d) x = factor n (d x) • gradient d x := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,real_inner_smul_left,inner_gradient_left,
    ((derivative n _).hasFDerivAt.comp x
      ((c.differentiable (by norm_num)) x).hasFDerivAt).fderiv]
  simp [mul_comm]

theorem decay {t : ℝ} (ht : t ≠ 0) : Tendsto (fun n => factor n t) atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := Nat.cast) (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have b := ((tendsto_pow_atTop (n:=2) (by norm_num)).comp a).atTop_mul_const (sq_pos_of_ne_zero ht)
  have e : Tendsto (fun n : ℕ => 1 + ((n:ℝ)+1)^2 * t^2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) b
  simpa only [factor,one_div,mul_pow,Pi.inv_def] using e.inv_tendsto_atTop

theorem on_zero (c : ContDiff ℝ 2 d) :
    ∀ᵐ x ∂volume, d x = 0 → gradient d x = 0 := by
  simpa using TauCeti.gradient_ae_eq_zero_on_level_set_of_contDiffOn
    (mu := volume) (Omega := ⊤) (w := d) (c.of_le (by norm_num)).contDiffOn 0

end Thin

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow

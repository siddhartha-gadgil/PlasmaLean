/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationAffine

/-! # A transverse root on each corrected normal line under a C¹ chart -/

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
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

namespace Geometry
open Audit.Custom

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {W P : Set Space}
    {b : Audit.Custom.Normal Ψ i} {g f : Label} {r s d : ℝ} {p q : Plane} {x : Space}

namespace Travel
variable {V : Space → Space} {Φ : Space ≃ₜ Space} {A : Space → ℝ} {K L t : ℝ}

def detector (A : Space → ℝ) (Φ Ψ : Space ≃ₜ Space) (i : CurvedFace) (p : Plane) (r : ℝ) :=
  A (Φ.symm (line Ψ i (r,p)))

theorem Gauge.travel (a : Gauge b A L d) (v : Speed V K) (j : MapAt V s Φ)
    (p : Plane) (m : |r| ≤ d) :
    |detector A Φ Ψ i p r - r| ≤ L*(|s| * K) := by
  have e := (a.lip (Φ.symm (line Ψ i (r,p))) (line Ψ i (r,p))).trans
    (mul_le_mul_of_nonneg_left (j.back v _) a.pos.le)
  rw [a.line_value m] at e
  exact e

theorem Gauge.near (a : Gauge b A L d) (v : Speed V K) (j : MapAt V s Φ)
    (k : L*(|s| * K) < d) (p : Plane) (m : |r| ≤ d) :
    ‖Φ.symm (line Ψ i (r,p)) - movedPoint Ψ i p‖ ≤ 2*d := by
  have d₀ : |s| * K ≤ d :=
    (le_mul_of_one_le_left (mul_nonneg (abs_nonneg s) v.pos.le) a.one).trans k.le
  refine (norm_sub_le_norm_sub_add_norm_sub _ (line Ψ i (r,p)) _).trans ?_
  rw [norm_line a.reg,two_mul]
  exact add_le_add ((j.back v _).trans d₀) m

theorem Gauge.strict (a : Gauge b A L d) (v : Speed V K) (j : MapAt V s Φ)
    (k : L*(|s| * K) < d) (n : |s| * K ≤ 1/8) (p : Plane) :
    StrictMonoOn (detector A Φ Ψ i p) (Icc (-d) d) := by
  intro t ht r hr tr
  let y := Φ.symm (line Ψ i (r,p))
  let x := Φ.symm (line Ψ i (t,p))
  have w : Φ y - Φ x = (r-t) • outward Ψ i p := by
    simp only [x,y,Φ.apply_symm_apply,line,sub_smul]
    abel
  have e := j.step v n y x
  rw [w] at e
  have f : ‖(r-t) • outward Ψ i p‖ = r-t := by
    rw [norm_smul,Real.norm_eq_abs,length a.reg,abs_of_pos (sub_pos.mpr tr),mul_one]
  have u : ‖y-x‖ ≤ 1/8 * ‖y-x‖ + (r-t) :=
    (norm_le_norm_sub_add _ _).trans (add_le_add e f.le)
  have b₀ : |⟪y-x,outward Ψ i p⟫ - (r-t)| ≤ 1/8 * ‖y-x‖ := by
    have h := (abs_real_inner_le_norm (y-x - (r-t) • outward Ψ i p) (outward Ψ i p))
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      length a.reg,one_pow,mul_one,mul_one] at h
    exact h.trans e
  have l : |A y-A x - ⟪y-x,outward Ψ i p⟫| ≤ 1/8 * ‖y-x‖ :=
    (a.affine p (a.near v j k p (abs_le.mpr ht)) (a.near v j k p (abs_le.mpr hr))).trans
      (mul_le_mul_of_nonneg_right a.radius (norm_nonneg _))
  change A x < A y
  linarith only [u,(abs_le.mp b₀).1,(abs_le.mp l).1,tr]

end Travel

end Geometry

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationRootBody

/-! # Quadratic height error uniformly over the corrected surface -/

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

def price (L K : ℝ) := L*((1+L)*K)^2 + K*((1+L)*K)

theorem height (v : Speed V K) (a : Gauge b A L d) (j : MapAt V s Φ)
    (m : Root b A Φ d g) (p : Plane) :
    |g p - s*⟪V (movedPoint Ψ i p),outward Ψ i p⟫| ≤ price L K * s^2 := by
  let w := movedPoint Ψ i p
  let y := line Ψ i (g p,p)
  let x := Φ.symm y
  let D := (1+L)*K
  have pl := a.pos
  have pk := v.pos
  have pd : 0 < D := by unfold D; positivity
  have bound : ‖x - w‖ ≤ D * |s| := by
    have q := a.travel v j p (m.fit p).le
    rw [m.vanishes,zero_sub,abs_neg] at q
    refine (norm_sub_le_norm_sub_add_norm_sub x y w).trans ?_
    have t : ‖y - w‖ = |g p| := norm_line a.reg i _ _
    rw [t]
    exact (add_le_add (j.back v y) q).trans_eq (by unfold D; ring)
  have e : A x = 0 := m.vanishes p
  have f : A w = 0 := (a.base p).self_of_nhds.trans (dist_zero b p)
  have d₀ : ‖w - w‖ ≤ D * |s| := by rw [sub_self,norm_zero]; positivity
  have u : |g p - s*⟪V x,outward Ψ i p⟫| ≤ L*(D * |s|)*(D * |s|) := by
    have z : x-w = g p • outward Ψ i p - s • V x := by
      have z₀ : x = w + g p • outward Ψ i p - s • V x := j.inverse y
      rw [sub_eq_iff_eq_add]
      exact z₀.trans (by abel)
    have r : |A x - A w - ⟪x-w,outward Ψ i p⟫| ≤ L*(D * |s|)*(D * |s|) :=
      (a.affine p d₀ bound).trans (mul_le_mul_of_nonneg_left bound (by positivity))
    rw [e,f,z,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,length a.reg,one_pow,mul_one,sub_zero,zero_sub,abs_neg] at r
    exact r
  have z : |s * ⟪V x - V w,outward Ψ i p⟫| ≤ |s| * (K*(D * |s|)) := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [length a.reg,mul_one]
    exact (v.lip x w).trans (mul_le_mul_of_nonneg_left bound pk.le)
  have t : g p - s*⟪V w,outward Ψ i p⟫ = g p - s*⟪V x,outward Ψ i p⟫ +
      s*⟪V x - V w,outward Ψ i p⟫ := by rw [inner_sub_left]; ring
  rw [show movedPoint Ψ i p = w from rfl,t]
  exact ((abs_add_le _ _).trans (add_le_add u z)).trans_eq (by
    unfold D price
    rw [← sq_abs s]
    ring)

end Travel

end Geometry

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

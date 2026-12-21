/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPolarDet

/-! # Analytic section coordinates with nonzero Jacobian -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open Fields Forms Contract
open scoped RealInnerProductSpace
open PlasmaLean.Circular.CoilControl.Newton

open scoped Topology

namespace SectionLift
variable {p : Poly} {F : Flow p (2*π)} {A B τ s : ℝ} {Z : ℝ → Plane}
    (l : SectionLift F A B τ s Z)

def coord (x : Plane) := l.e.symm (s • polarPoint A B x)

theorem coord_analytic {x : Plane} (hi : x.2 ∈ Icc (1:ℝ) 5) : AnalyticAt ℝ l.coord x :=
  (l.inverse x hi).comp (f := s • polarPoint A B) (x := x)
    (analyticAt_const.smul (polar_analytic A B x (zero_lt_one.trans_le hi.1)))

theorem coord_det (ha : 0 < A) (hb : 0 < B) (hs : s ≠ 0) {x : Plane}
    (hi : x.2 ∈ Icc (1:ℝ) 5) : (fderiv ℝ l.coord x).det ≠ 0 := by
  have pos := zero_lt_one.trans_le hi.1
  have cp := polar_analytic A B x pos
  have cs : ContinuousAt (s • polarPoint A B) x := cp.continuousAt.const_smul s
  have germ : l.e ∘ l.coord =ᶠ[𝓝 x] s • polarPoint A B := by
    filter_upwards [cs.eventually (l.e.open_target.eventually_mem (l.rep x hi).1)] with w hw
    exact l.e.right_inv hw
  have de : DifferentiableAt ℝ l.e (l.coord x) := (l.regular x hi).2.1.differentiableAt
  have eq := congrArg ContinuousLinearMap.det (germ.fderiv_eq (𝕜 := ℝ))
  have mul (L M : Plane →L[ℝ] Plane) : (L.comp M).det = L.det * M.det :=
    LinearMap.det_comp L.toLinearMap M.toLinearMap
  have scale (L : Plane →L[ℝ] Plane) : (s • L).det = s ^ Module.finrank ℝ Plane * L.det :=
    LinearMap.det_smul s L.toLinearMap
  rw [fderiv_comp x de (l.coord_analytic hi).differentiableAt,
    fderiv_const_smul cp.differentiableAt, mul, scale] at eq
  intro e
  rw [e,mul_zero] at eq
  exact (mul_ne_zero (pow_ne_zero _ hs) (polar_det_ne ha hb pos)) eq.symm

end SectionLift
end PlasmaLean.Circular.Construction.Flow

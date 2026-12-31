/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSectionsR3Coordinates

/-! # Analytic straightening beyond the edges of the closed annulus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace SectionAudit
open Metric

variable {p : Poly} {F : Flow p (2*π)} {A B τ s : ℝ}
  {e : OpenPartialHomeomorph Plane Plane} {E : Plane → Plane}

abbrev larger : Set Plane := univ ×ˢ Ioo (1/2:ℝ) 6

def coords (e : OpenPartialHomeomorph Plane Plane) (A B s : ℝ) (x : Plane) :=
  e.symm (s • polarPoint A B x)

namespace Wide
variable (w : Wide F A B τ s e E)

include w

theorem coord_analytic {x : Plane} (hi : x.2 ∈ Icc (1/2:ℝ) 6) : AnalyticAt ℝ (coords e A B s) x :=
  (w.inverse x hi).comp (f := s • polarPoint A B) (x := x)
    (analyticAt_const.smul (polar_analytic A B x ((show (0:ℝ) < 1/2 by norm_num).trans_le hi.1)))

theorem coord_det (ha : 0 < A) (hb : 0 < B) (hs : s ≠ 0) {x : Plane}
    (hi : x.2 ∈ Icc (1/2:ℝ) 6) : (fderiv ℝ (coords e A B s) x).det ≠ 0 := by
  have pos := (show (0:ℝ) < 1/2 by norm_num).trans_le hi.1
  have cp := polar_analytic A B x pos
  have cs : ContinuousAt (s • polarPoint A B) x := cp.continuousAt.const_smul s
  have germ : e ∘ (coords e A B s) =ᶠ[𝓝 x] s • polarPoint A B := by
    filter_upwards [cs.eventually (e.open_target.eventually_mem (w.rep x hi).1)] with w hw
    exact e.right_inv hw
  have de : DifferentiableAt ℝ e ((coords e A B s) x) := (w.regular x hi).2.1.differentiableAt
  have eq := congrArg ContinuousLinearMap.det (germ.fderiv_eq (𝕜 := ℝ))
  have mul (L M : Plane →L[ℝ] Plane) : (L.comp M).det = L.det * M.det :=
    LinearMap.det_comp L.toLinearMap M.toLinearMap
  have scale (L : Plane →L[ℝ] Plane) : (s • L).det = s ^ Module.finrank ℝ Plane * L.det :=
    LinearMap.det_smul s L.toLinearMap
  rw [fderiv_comp x de (w.coord_analytic hi).differentiableAt,
    fderiv_const_smul cp.differentiableAt, mul, scale] at eq
  intro e
  rw [e,mul_zero] at eq
  exact (mul_ne_zero (pow_ne_zero _ hs) (polar_det_ne ha hb pos)) eq.symm

theorem image (x : Plane) (h : x.2 ∈ Icc (1:ℝ) 5) :
    twistStep τ s E x ∈ larger := by
  have t := (w.small.global x (room' h)).2 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at t
  have j : |s^2 * (E x).2| ≤ 1/4 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg s)]
    exact (mul_le_mul_of_nonneg_left (max_lt_iff.mp t).2.le (sq_nonneg _)).trans w.tiny.le
  refine ⟨trivial,?_⟩
  change x.2 + s^2 * (E x).2 ∈ Ioo (1/2:ℝ) 6
  constructor <;> linarith [(abs_le.mp j).1,(abs_le.mp j).2,h.1,h.2]

theorem analytic (ha : 0 < A) (hb : 0 < B) (hs : s ≠ 0) :
    AnalyticOnNhd ℝ (twistStep τ s E) larger := by
  intro x hx
  have hi := Ioo_subset_Icc_self hx.2
  have good := w.regular x hi
  let P := fun y => s • polarPoint A B y
  have ap : AnalyticAt ℝ P x :=
    (show AnalyticAt ℝ (fun _ : Plane => s) x from analyticAt_const).smul
      (polar_analytic A B x ((show (0:ℝ) < 1/2 by norm_num).trans_le hi.1))
  have ay := (w.inverse x hi).comp (f := P) ap
  have ar := (F.return_analytic _ good.inside).comp (f := e.symm ∘ P) ay
  have ae := good.1.comp (f := F.returnMap ∘ e.symm ∘ P) ar
  have nh : univ ×ˢ Icc (1/2:ℝ) 6 ∈ 𝓝 x :=
    prod_mem_nhds univ_mem (Icc_mem_nhds hx.2.1 hx.2.2)
  have ct : ContinuousAt (twistStep τ s E) x := by
    have h := (w.small.global x hi).1.continuousAt
    unfold twistStep
    fun_prop
  apply polar_unwrap ha hb ct (w.rep x hi).2.2.1
  apply ((show AnalyticAt ℝ (fun _ : Plane => s⁻¹) x from analyticAt_const).smul ae).congr
  filter_upwards [nh] with y hy
  change s⁻¹ • e (F.returnMap (e.symm (s • polarPoint A B y))) = _
  rw [(w.rep y hy.2).2.2.2,inv_smul_smul₀ hs]

end Wide

end SectionAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

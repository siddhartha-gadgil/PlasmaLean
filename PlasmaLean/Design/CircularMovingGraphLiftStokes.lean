/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSmallLift
public import PlasmaLean.Design.CircularMovingGraphMovedActual

/-! # Stokes estimate for vector tests of frozen variations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace Fields.QSRank
open scoped RealInnerProductSpace

variable {Ψ : Space ≃ₜ Space} {i : CurvedFace} {U S K : Set Space}
    {V B A : Space → Space} {g : Label}

private theorem pair_eq {μ : Measure Space} {v w : Space → Space}
    (mv : MemLp v 2 μ) (mw : MemLp w 2 μ) :
    ⟪mv.toLp v, mw.toLp w⟫ = ∫ x, ⟪v x,w x⟫ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mv.coeFn_toLp,mw.coeFn_toLp] with x hx hy
  rw [hx,hy]

private theorem stokes_pair (cp : IsCompact S) (inc : U ⊆ S) (ca : Continuous A)
    (cb : Continuous B) :
    (∫ x in U, ⟪A x,B x⟫)^2 ≤ Load.energy U A * Load.energy U B := by
  have m {f : Space → Space} (c : Continuous f) : MemLp f 2 (volume.restrict U) :=
    (memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).2
      ((c.norm.pow 2).continuousOn.integrableOn_compact cp |>.mono_set inc)
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm
    ((m ca).toLp _) ((m cb).toLp _)) 2
  rw [sq_abs,mul_pow,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    pair_eq (m ca) (m cb),pair_eq (m ca) (m ca),pair_eq (m cb) (m cb)] at h
  simp only [real_inner_self_eq_norm_sq] at h
  exact h

private theorem curl_ct (ca : ContDiff ℝ 1 A) : Continuous (fieldCurl A) := by
  have da := ca.continuous_fderiv one_ne_zero
  unfold fieldCurl curlOp
  fun_prop

theorem stokes_energy (cp : IsCompact S) (inc : U ⊆ S) (cv : ContDiff ℝ 1 V)
    (cb : ContDiff ℝ 1 B) (ca : ContDiff ℝ 1 A) :
    (∫ x in U, fieldDiv (fun y => cross (cross (V y) (B y)) (A y)) x)^2 ≤
      2*Load.energy U A * Load.energy U (frozen V B) +
      2*Load.energy U (fun y => cross (B y) (fieldCurl A y)) * Load.energy U V := by
  have cf : ContDiff ℝ 1 (fun y => cross (V y) (B y)) :=
    (crossBilinear.contDiff.comp cv).clm_apply cb
  have c : Continuous (frozen V B) := curl_ct cf
  have d : Continuous (fun y => cross (B y) (fieldCurl A y)) :=
    (crossBilinear.continuous.comp cb.continuous).clm_apply (curl_ct ca)
  have eq (x) : fieldDiv (fun y => cross (cross (V y) (B y)) (A y)) x =
      ⟪A x,frozen V B x⟫ - ⟪cross (B x) (fieldCurl A x),V x⟫ := by
    rw [curl_div_pair cf ca,real_inner_comm _ (A x)]
    unfold frozen
    congr 1
    simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  simp_rw [eq]
  rw [integral_sub (((ca.continuous.inner c).continuousOn.integrableOn_compact cp).mono_set inc)
    (((d.inner cv.continuous).continuousOn.integrableOn_compact cp).mono_set inc)]
  have bound (a b : ℝ) : (a-b)^2 ≤ 2*a^2 + 2*b^2 := by nlinarith [sq_nonneg (a+b)]
  apply (bound _ _).trans
  rw [mul_assoc,mul_assoc 2 (Load.energy _ _)]
  exact add_le_add (mul_le_mul_of_nonneg_left (stokes_pair cp inc ca.continuous c) (by norm_num))
    (mul_le_mul_of_nonneg_left (stokes_pair cp inc d cv.continuous) (by norm_num))

/-- Every compatible vector test controls the normal displacement by an
arbitrarily small multiple of magnetic energy and a finite multiple of mass. -/
def TraceControl (T N : Map3) (B : Space → Space) (D : Set Space) : Prop :=
  ∀ u : Map3, ContDiff ℝ 1 u → (∀ p q, T p = T q → u p = u q) →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Space → Space) (h : Label),
      ContDiff ℝ 1 V → (∀ q, ⟪V (T q),N q⟫ = h q) →
      (SmoothBoundary.cell (fun q => h q * (faceJac T q * ⟪u q,B (T q)⟫)))^2 ≤
        ε * Load.energy D (frozen V B) + C * Load.energy D V

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

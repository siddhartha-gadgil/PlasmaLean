/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSampleMass

/-! # Monotonicity of the flux and sampling bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


theorem DensityFlux.enlarge {ρ : Plane → ℂ} {K X : Map3} {C B E A h : ℝ}
    (f : DensityFlux ρ K X C E 0 h) (pc : 0 < C) (pe : 0 ≤ E) (ph : 0 < h)
    (cb : C ≤ B) (ea : E ≤ A) : DensityFlux ρ K X B A 0 h := by
  intro U u F af per
  have cf : ContDiff ℝ 1 (Function.uncurry F) := af.contDiff
  have pl : 0 ≤ ∫ r in (0:ℝ)..h, cylinderFirst F r := by
    apply intervalIntegral.integral_nonneg ph.le
    intro r _
    obtain ⟨d,e⟩ := cylinder_smooth cf
    have c (w) : Continuous (faceDx (F r) w) :=
      (d w).comp (continuous_const.prodMk continuous_id)
    have n : Continuous (normalDx F r) := e.comp (continuous_const.prodMk continuous_id)
    exact add_nonneg (add_nonneg (add_nonneg (faceCost_nonneg (smooth_face cf r).continuous)
      (faceCost_nonneg (c (1,0)))) (faceCost_nonneg (c (0,1)))) (faceCost_nonneg n)
  refine (f U u F af per).trans ?_
  simp only [zero_mul,add_zero]
  exact mul_le_mul cb (mul_le_mul_of_nonneg_right ea pl) (mul_nonneg pe pl) (pc.le.trans cb)

theorem CurvedFace.Sampling.enlarge {i : CurvedFace} {Φ : ℝ → Space ≃ₜ Space}
    {S : Finset FaceMode} {E A : ℝ} (f : i.Sampling Φ S E) (e : E ≤ A) :
    i.Sampling Φ S A := by
  obtain ⟨T,act,em,sum,dual,mean,low⟩ := f
  exact ⟨T,act,em,sum,dual,mean.trans e,fun k hk => (low k hk).trans e⟩

end PlasmaLean.Circular.Construction.Flow.Persist

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMinimumBulkLimit

/-! # Uniform two-sided stretch near the identity on compact sets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open Filter Topology

open scoped ComplexConjugate

open MeasureTheory


private def ratio (Φ : Space ≃ₜ Space) (x : Space) :=
  ‖fderiv ℝ Φ x‖^2 / |(fderiv ℝ Φ x).det|

private theorem ratio_cont {Φ : ℝ → Space ≃ₜ Space}
    (reg : ContDiff ℝ 2 (fun p : ℝ × Space => Φ p.1 p.2))
    (nz : ∀ s x, (fderiv ℝ (Φ s) x).det ≠ 0) :
    Continuous (fun p : ℝ × Space => ratio (Φ p.1) p.2) := by
  have c : Continuous (fun p : ℝ × Space => fderiv ℝ (Φ p.1) p.2) := by
    convert (reg.continuous_fderiv (by norm_num)).clm_comp
      (continuous_const (y := ContinuousLinearMap.inr ℝ ℝ Space)) using 1
    funext p
    have line : HasFDerivAt (fun x : Space => (p.1,x))
        (ContinuousLinearMap.inr ℝ ℝ Space) p.2 :=
      (hasFDerivAt_const p.1 _).prodMk (hasFDerivAt_id _)
    exact ((reg.differentiable (by norm_num) p).hasFDerivAt.comp _ line).fderiv
  exact (c.norm.pow 2).div (ContinuousLinearMap.continuous_det.comp c).abs
    (fun p => abs_ne_zero.mpr (nz _ _))

private theorem ratio_id {Φ : Space ≃ₜ Space} (id0 : ∀ x, Φ x = x) (x : Space) :
    ratio Φ x = 1 := by
  have eq : (⇑Φ) = id := funext id0
  have det : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
  simp [ratio,eq,det]

private theorem ratio_bound {Φ : Space ≃ₜ Space} {x : Space} {K : ℝ}
    (nz : (fderiv ℝ Φ x).det ≠ 0) (bd : ratio Φ x ≤ K) (w : Space) :
    ‖fderiv ℝ Φ x w‖^2 ≤ K * |(fderiv ℝ Φ x).det| * ‖w‖^2 := by
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ Φ x).le_opNorm w) 2)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (abs_pos.mpr nz)).mp bd) (sq_nonneg _)

theorem uniform_stretch {D : Set Space} (cp : IsCompact D) (Φ : ℝ → Space ≃ₜ Space)
    (id0 : ∀ x, Φ 0 x = x) (reg : ContDiff ℝ 2 (fun p : ℝ × Space => Φ p.1 p.2))
    (inv : ContDiff ℝ 2 (fun p : ℝ × Space => (Φ p.1).symm p.2)) :
    ∃ K : ℝ → ℝ, Tendsto K (𝓝[≠] 0) (𝓝 1) ∧ ∀ᶠ s in 𝓝[≠] (0:ℝ),
      StretchBound (Φ s) D (K s) ∧ StretchBound (Φ s).symm (Φ s '' D) (K s) := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp cp
  have a (s) : ContDiff ℝ 1 (Φ s) :=
    (reg.comp (f := fun x : Space => (s,x)) (by fun_prop)).of_le (by norm_num)
  have b (s) : ContDiff ℝ 1 (Φ s).symm :=
    (inv.comp (f := fun x : Space => (s,x)) (by fun_prop)).of_le (by norm_num)
  have nz (s) := homeo_nz (Φ s) (a s) (b s)
  have iz (s) := homeo_nz (Φ s).symm (b s) (a s)
  let G : C(ℝ × D, ℝ) := ⟨fun p =>
    max (ratio (Φ p.1) p.2) (ratio (Φ p.1).symm (Φ p.1 p.2)) - 1, by
      have c : Continuous (fun p : ℝ × D => (p.1,(p.2:Space))) := by fun_prop
      exact (((ratio_cont reg nz).comp c).max
        ((ratio_cont (Φ := fun s => (Φ s).symm) inv iz).comp
          (continuous_fst.prodMk (reg.continuous.comp c)))).sub continuous_const⟩
  let K := fun s => 1 + ‖G.curry s‖
  have sym (x) : (Φ 0).symm x = x := (Φ 0).injective (by rw [Homeomorph.apply_symm_apply,id0])
  have g0 : G.curry 0 = 0 := by
    ext x
    change max (ratio (Φ 0) x) (ratio (Φ 0).symm (Φ 0 x)) - 1 = 0
    rw [ratio_id id0,ratio_id sym,max_self,sub_self]
  have ck : Continuous K := continuous_const.add G.curry.continuous.norm
  refine ⟨K,?_,Eventually.of_forall fun s => ?_⟩
  · have h0 : K 0 = 1 := by simp [K,g0]
    rw [← h0]
    exact ck.continuousAt.continuousWithinAt
  · have bd (x) (hx : x ∈ D) :
        max (ratio (Φ s) x) (ratio (Φ s).symm (Φ s x)) ≤ K s := by
      have h := (G.curry s).norm_coe_le_norm ⟨x,hx⟩
      rw [Real.norm_eq_abs] at h
      exact sub_le_iff_le_add'.mp ((le_abs_self _).trans h)
    constructor
    · exact fun x hx => ratio_bound (nz s x) ((le_max_left _ _).trans (bd x hx))
    · rintro _ ⟨x,hx,rfl⟩
      exact ratio_bound (iz s _) ((le_max_right _ _).trans (bd x hx))

end PlasmaLean.Circular.Construction.Flow.Persist

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionEdgePoint

/-! # One-sided localized exponential probes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {D U W : Set Space} {z X : Space} {M R k δ : ℝ}

/-- Smooth monotone onset preserves the large derivative of an
exponential test and makes its entire negative half-line invisible. -/
theorem onset (k : ℝ) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ t, 0 ≤ F t) ∧
      (∀ t, 0 < t → 0 < F t) ∧ (∀ t, t ≤ 0 → F t = 0) ∧
      ∀ t, k * F t ≤ deriv F t := by
  let F (t : ℝ) := Real.exp (k*t) * Real.smoothTransition t
  have c : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  refine ⟨F,(contDiff_const.mul contDiff_id).exp.mul c,
    fun t => mul_nonneg (Real.exp_pos _).le (Real.smoothTransition.nonneg _),
    fun _ h => mul_pos (Real.exp_pos _) (Real.smoothTransition.pos_of_pos h),?_,?_⟩
  · intro t h
    exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos h)
  intro t
  have u := (((hasDerivAt_id' t).const_mul k).exp).mul
    ((c.differentiable (by simp) t).hasDerivAt)
  have e : deriv F t = _ := u.deriv
  rw [e]
  unfold F
  linarith only [mul_nonneg (Real.exp_pos (k*t)).le
    (Real.smoothTransition.monotone.deriv_nonneg (x:=t))]

/-- On the occupied set this test vanishes far from the contact
point. Where it is active the flux derivative still has a fixed gain. -/
theorem shape (b : ∀ x ∈ D, 2 * ⟪X,x-z⟫ ≤ ‖x-z‖^2)
    (p : 0 < R) (m : 2*R*M ≤ δ/2) (q : 0 < δ) (l : 0 < k) :
    ∃ f : Space → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 ≤ f x) ∧ 0 < f z ∧
      (∀ x ∈ D, x ∉ closedBall z R → f =ᶠ[𝓝 x] fun _ => 0) ∧
      ∀ x ∈ closedBall z R, ∀ J : Space, ‖J‖ ≤ M → δ ≤ ⟪X,J⟫ →
        f x * (k * (δ/2)) ≤ fderiv ℝ f x J := by
  obtain ⟨F,c,n,r,w,h⟩ := onset k
  let φ (x : Space) := ⟪X,x-z⟫ - ‖x-z‖^2 + R^2/4
  have co : ContDiff ℝ ∞ φ := by
    have v : ContDiff ℝ ∞ (fun x : Space => x-z) := contDiff_id.sub contDiff_const
    exact ((contDiff_const.inner ℝ v).sub (v.norm_sq ℝ)).add contDiff_const
  refine ⟨F ∘ φ,c.comp co,fun x => n _,r _ (by simp [φ]; positivity),?_,?_⟩
  · intro x hx g
    rw [mem_closedBall,dist_eq_norm] at g
    have a : φ x < 0 := by
      unfold φ
      linarith only [b x hx,sq_nonneg R,pow_lt_pow_left₀ (lt_of_not_ge g) p.le (by norm_num : (2:ℕ) ≠ 0)]
    filter_upwards [co.continuous.continuousAt.eventually (gt_mem_nhds a)] with y hy
    exact w _ hy.le
  intro x hx J mj d
  have v := (hasFDerivAt_id (𝕜:=ℝ) x).sub_const z
  have a := ((((innerSL ℝ X).hasFDerivAt.comp x v).sub v.norm_sq).add_const (R^2/4))
  have e := ((c.differentiable (by simp) (φ x)).hasDerivAt.comp_hasFDerivAt x a).fderiv
  rw [e]
  change F (φ x) * (k * (δ/2)) ≤
    deriv F (φ x) * (⟪X,J⟫ - (2:ℕ) • ⟪x-z,J⟫)
  rw [two_nsmul,← two_mul]
  rw [← mul_assoc,mul_comm (F (φ x)) k]
  exact mul_le_mul (h _) (quadratic_gain m hx mj d) (half_pos q).le
    ((mul_nonneg l.le (n _)).trans (h _))

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

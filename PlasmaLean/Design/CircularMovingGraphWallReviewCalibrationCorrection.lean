/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationPoisson

/-! # Normal power corrections to the divergence preserving exact closedness -/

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

namespace CollarField
open Geometry Audit.Custom
open CoilControl.Newtonian Newtonian.Smooth
open Fields.QSRank AmbientShift

variable {U D N : Set Space} {x : Space} {B X : Space → Space} {u v d : Space → ℝ}
    {i : CurvedFace} {Ψ : Space ≃ₜ Space} {b : Audit.Custom.Normal Ψ i}

open GraphJet
private theorem inverse_factor {n : ℕ} (c : ContDiff ℝ ((n : WithTop ℕ∞)+1) d) :
    ∃ a : Space → ℝ, ContDiff ℝ n a ∧ ∀ x, ‖gradient d x‖ = 1 →
      ∀ᶠ y in 𝓝 x, ⟪gradient d y,gradient d y⟫ * a y = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  let S := fun x => ⟪gradient d x,gradient d x⟫
  have cs : ContDiff ℝ n S := (grad_reg c).inner ℝ (grad_reg c)
  have pos (x : Space) : 0 < S x + b (S x) := by
    rcases (show 0 ≤ S x from real_inner_self_nonneg).eq_or_lt with e|e
    · rw [← e,b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)]
      norm_num
    exact add_pos_of_pos_of_nonneg e b.nonneg
  refine ⟨fun x => (S x + b (S x))⁻¹,(cs.add (b.contDiff.comp cs)).inv
    (fun x => (pos x).ne'),?_⟩
  intro x hx
  have sx : 1/2 < S x := by simp [S,hx]; norm_num
  filter_upwards [cs.continuous.continuousAt.eventually (lt_mem_nhds sx)] with y hy
  change (1:ℝ)/2 < S y at hy
  have z : b (S y) = 0 := b.zero_of_le_dist (by
    rw [Real.dist_eq,sub_zero,abs_of_pos (by linarith : 0 < S y)]
    exact hy.le)
  change S y * (S y + b (S y))⁻¹ = _
  rw [z,add_zero,mul_inv_cancel₀ (by linarith : S y ≠ 0)]

/-- Resolve the divergence of a prescribed closed extension to a fixed order
at the reference sheet. The correcting potential has vanishing first jet. -/
theorem solve (k n : ℕ) {u : Space → ℝ}
    (cu : ContDiff ℝ (↑(n+2*k) : WithTop ℕ∞) u)
    (cd : ContDiff ℝ (↑(n+2*k+2) : WithTop ℕ∞) d) :
    ∃ v g : Space → ℝ, ContDiff ℝ (↑(n+2) : WithTop ℕ∞) v ∧ ContDiff ℝ n g ∧
      (∀ x, d x = 0 → v x = 0 ∧ gradient v x = 0) ∧
      ∀ x, ‖gradient d x‖ = 1 → ∀ᶠ y in 𝓝 x, u y + lap v y = d y ^ k * g y := by
  induction k generalizing n with
  | zero =>
    simp only [mul_zero,add_zero] at cu cd
    have zero : gradient (0:Space → ℝ) = 0 := by
      funext x
      simp [_root_.gradient,Pi.zero_def]
    refine ⟨0,u,contDiff_const,cu,fun x _ => ⟨rfl,congrFun zero x⟩,fun x _ => ?_⟩
    exact Eventually.of_forall fun y => by simp [GraphJet.lap,fieldDiv,divOp,Pi.zero_def]
  | succ k ih =>
    obtain ⟨v,g,cv,cg,ev,hg⟩ := ih (n+2)
      (cu.of_le (by exact_mod_cast (show n+2+2*k ≤ n+2*(k+1) by omega)))
      (cd.of_le (by exact_mod_cast (show n+2+2*k+2 ≤ n+2*(k+1)+2 by omega)))
    have c3 : ContDiff ℝ (↑(n+2) + 1 : WithTop ℕ∞) d :=
      cd.of_le (by exact_mod_cast (show n+2+1 ≤ n+2*(k+1)+2 by omega))
    obtain ⟨a,ca,ha⟩ := inverse_factor (n := n+2) c3
    let f := fun x => -(g x * a x) / (((k:ℝ)+2)*(k+1))
    have cf : ContDiff ℝ (↑(n+2) : WithTop ℕ∞) f := ((cg.mul ca).neg).div_const _
    let r := fun x => d x * lap f x + ((k:ℝ)+2) * lap d x * f x +
        2*((k:ℝ)+2)*⟪gradient d x,gradient f x⟫
    have c2 : ContDiff ℝ (↑(n+2) : WithTop ℕ∞) d := c3.of_le (by simp)
    have c : ContDiff ℝ 2 d := c2.of_le (by norm_num)
    have b : ContDiff ℝ 2 f := cf.of_le (by norm_num)
    have t : ContDiff ℝ 2 v := cv.of_le (by norm_num)
    refine ⟨v + (d^(k+2))*f,r,(cv.of_le (by simp)).add ((c2.pow _).mul cf),?_,?_,?_⟩
    · have ld : ContDiff ℝ n (lap d) := lap_reg (c2.of_le (by push_cast; exact le_of_eq (by ring)))
      have lf : ContDiff ℝ n (lap f) := lap_reg (cf.of_le (by push_cast; exact le_of_eq (by ring)))
      have gd : ContDiff ℝ n (gradient d) := grad_reg (c2.of_le (by push_cast; gcongr; norm_num))
      have gf : ContDiff ℝ n (gradient f) := grad_reg (cf.of_le (by push_cast; gcongr; norm_num))
      exact (((c2.of_le (by simp)).mul lf).add ((contDiff_const.mul ld).mul
        (cf.of_le (by simp)))).add (contDiff_const.mul (gd.inner ℝ gf))
    · intro x hx
      obtain ⟨e,z⟩ := ev x hx
      refine ⟨by simp [hx,e],?_⟩
      rw [← z]
      apply ext_inner_right ℝ
      intro y
      have cp : ContDiff ℝ 2 (d^(k+2)) := c.pow _
      have cm : ContDiff ℝ 2 (d^(k+2)*f) := cp.mul b
      rw [inner_gradient_left,inner_gradient_left,
        fderiv_add (t.differentiable (by norm_num) x)
          (cm.differentiable (by norm_num) x),
        fderiv_mul (cp.differentiable (by norm_num) x)
          (b.differentiable (by norm_num) x),fderiv_pow _ (c.differentiable (by norm_num) x)]
      simp [hx]
    · intro x hx
      filter_upwards [hg x hx,ha x hx] with y gy ay
      rw [lap_add (g := d^(k+2)*f) t ((c.pow (k+2)).mul b),← add_assoc,gy,lap_power_mul c b k]
      have z : ((k:ℝ)+2)*(k+1)*⟪gradient d y,gradient d y⟫*f y = -g y := by
        unfold f
        field_simp
        linear_combination -g y * ay
      rw [z]
      unfold r
      ring

end CollarField

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

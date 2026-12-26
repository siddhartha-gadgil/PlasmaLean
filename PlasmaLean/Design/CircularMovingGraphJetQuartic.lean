/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphJetHarmonic

/-! # Third-order remainders and a quartic Laplacian formula -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphJet

open Fields.QSRank
open Metric
open scoped ContDiff


open scoped RealInnerProductSpace




variable {d u : Space → ℝ}


/-- Vanishing of the full jet of order two at a given point. -/
structure Vanishing (x : Space) (f : Space → ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  zero : f x = 0
  first : fderiv ℝ f x = 0
  second : fderiv ℝ (fderiv ℝ f) x = 0

variable {x : Space} {a b c : Space → ℝ}

theorem Vanishing.add (h : Vanishing x a) (k : Vanishing x b) : Vanishing x (a+b) := by
  have eq : fderiv ℝ (a+b) = fderiv ℝ a + fderiv ℝ b := funext fun y =>
    fderiv_add (h.smooth.differentiable (by norm_num) y) (k.smooth.differentiable (by norm_num) y)
  have da : ContDiff ℝ 1 (fderiv ℝ a) := h.smooth.fderiv_right (by norm_num)
  have db : ContDiff ℝ 1 (fderiv ℝ b) := k.smooth.fderiv_right (by norm_num)
  exact ⟨h.smooth.add k.smooth,by simp [h.zero,k.zero],by simp [eq,h.first,k.first],by
    rw [eq,fderiv_add (da.differentiable one_ne_zero x) (db.differentiable one_ne_zero x),
      h.second,k.second,add_zero]⟩

theorem vanishing_three (ca : ContDiff ℝ 2 a) (cb : ContDiff ℝ 2 b) (cc : ContDiff ℝ 2 c)
    (za : a x = 0) (zb : b x = 0) (zc : c x = 0) : Vanishing x ((a*b)*c) := by
  have ab : ContDiff ℝ 2 (a*b) := ca.mul cb
  have dab := ab.differentiable (by norm_num)
  have dc := cc.differentiable (by norm_num)
  have zd : fderiv ℝ (a*b) x = 0 := by
    rw [fderiv_mul (ca.differentiable (by norm_num) x) (cb.differentiable (by norm_num) x)]
    simp [za,zb]
  have eq : fderiv ℝ ((a*b)*c) = (a*b) • fderiv ℝ c + c • fderiv ℝ (a*b) := by
    funext y
    rw [fderiv_mul (dab y) (dc y)]
    rfl
  refine ⟨ab.mul cc,by simp [za],by simp [eq,za,zc],?_⟩
  have da' : ContDiff ℝ 1 (fderiv ℝ (a*b)) := ab.fderiv_right (by norm_num)
  have dc' : ContDiff ℝ 1 (fderiv ℝ c) := cc.fderiv_right (by norm_num)
  rw [eq]
  have h := (((dab x).hasFDerivAt.smul (dc'.differentiable one_ne_zero x).hasFDerivAt).add
    ((dc x).hasFDerivAt.smul (da'.differentiable one_ne_zero x).hasFDerivAt)).fderiv
  simpa [za,zc,zd] using h

private theorem grad_prod {f g : Space → ℝ} (a : ContDiff ℝ 2 f) (b : ContDiff ℝ 2 g) :
    gradient (f*g) = f • gradient g + g • gradient f := by
  funext x
  apply ext_inner_right ℝ
  intro y
  change _ = ⟪f x • gradient g x + g x • gradient f x,y⟫
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_gradient_left,
    inner_gradient_left,inner_gradient_left,
    fderiv_mul (a.differentiable (by norm_num) x) (b.differentiable (by norm_num) x)]
  rfl


theorem lap_four (cd : ContDiff ℝ 2 d) (ch : ContDiff ℝ 2 u) (y : Space) :
    lap ((d*d)*(d*(d*u))) y = 12 * d y ^ 2 * ⟪gradient d y,gradient d y⟫ * u y +
      d y ^ 3 * (4 * lap d y * u y + 8 * ⟪gradient d y,gradient u y⟫ + d y * lap u y) := by
  rw [lap_cube (g := d*u) cd (cd.mul ch),lap_mul (g := d*u) cd (cd.mul ch),lap_mul cd ch,grad_prod cd ch]
  simp only [Pi.mul_apply,Pi.add_apply,show (d • gradient u) y = d y • gradient u y from rfl,
    show (u • gradient d) y = u y • gradient d y from rfl,inner_add_right,real_inner_smul_right]
  ring

end Persist.GraphJet
end PlasmaLean.Circular.Construction.Flow

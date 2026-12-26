/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphJetLaplacian

/-! # Quadratic and cubic boundary corrections for the Laplacian -/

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

/-- The quadratic and cubic corrections leave the first jet unchanged. -/
private theorem zero_product {a b r : Space → ℝ} {x : Space}
    (ca : Differentiable ℝ a) (cb : Differentiable ℝ b) (cr : Differentiable ℝ r)
    (za : a x = 0) (zb : b x = 0) :
    HasFDerivAt (fun y => a y * b y * r y) (0 : Space →L[ℝ] ℝ) x := by
  simpa only [Pi.mul_apply,za,zb,zero_mul,zero_smul,add_zero,smul_zero] using!
    (((ca x).hasFDerivAt.mul (cb x).hasFDerivAt).mul (cr x).hasFDerivAt)

/-- Correct any prescribed potential along a unit-gradient level set. The
coefficient of the quadratic correction is chosen so division by the squared
gradient is unnecessary, including outside the collar where it can vanish. -/
theorem correct (cu : ContDiff ℝ 8 u) (cd : ContDiff ℝ 8 d) :
    ∃ v : Space → ℝ, ContDiff ℝ 5 v ∧
      (∀ x, d x = 0 → v x = u x ∧ gradient v x = gradient u x) ∧
      ∀ x, d x = 0 → ‖gradient d x‖ = 1 →
        lap v x = 0 ∧ fderiv ℝ (lap v) x = 0 := by
  let q := fun x => ⟪gradient d x,gradient d x⟫
  let f := fun x => (q x - 2) * lap u x / 2
  let g := fun x => -(2 * lap d x * f x + 4 * ⟪gradient d x,gradient f x⟫) / 6
  let v := u + (d*d)*f + (d*d)*(d*g)
  have gl : ContDiff ℝ 6 (gradient d) := grad_reg (cd.of_le (by norm_num))
  have dl : ContDiff ℝ 6 (lap d) := lap_reg (by norm_num; exact cd)
  have ul : ContDiff ℝ 6 (lap u) := lap_reg (by norm_num; exact cu)
  have cq : ContDiff ℝ 6 q := gl.inner ℝ gl
  have cf : ContDiff ℝ 6 f :=
    (((cq.sub contDiff_const).mul ul).div_const _)
  have gf : ContDiff ℝ 5 (gradient f) := grad_reg (by norm_num; exact cf)
  have cf5 : ContDiff ℝ 5 f := cf.of_le (by norm_num)
  have gl5 : ContDiff ℝ 5 (gradient d) := gl.of_le (by norm_num)
  have cg : ContDiff ℝ 5 g :=
    ((((contDiff_const.mul (dl.of_le (by norm_num))).mul cf5).add
      (contDiff_const.mul (gl5.inner ℝ gf))).neg.div_const _)
  have cd5 : ContDiff ℝ 5 d := cd.of_le (by norm_num)
  have cv : ContDiff ℝ 5 v :=
    ((cu.of_le (by norm_num)).add ((cd5.mul cd5).mul cf5)).add
      ((cd5.mul cd5).mul (cd5.mul cg))
  refine ⟨v,cv,?_,?_⟩
  · intro x hx
    have dd := cd.differentiable (by norm_num)
    have df := cf.differentiable (by norm_num)
    have dg := cg.differentiable (by norm_num)
    have dv : HasFDerivAt v (fderiv ℝ u x) x := by
      have h := (((cu.differentiable (by norm_num) x).hasFDerivAt).add
        (zero_product dd dd df hx hx)).add (zero_product dd dd (dd.mul dg) hx hx)
      rw [add_zero,add_zero] at h
      exact h
    exact ⟨by simp [v,hx],by simp only [_root_.gradient,dv.fderiv]⟩
  let s := fun x => q x - 1
  let R := fun x => lap f x + (2 * lap d x * g x + 4 * ⟪gradient d x,gradient g x⟫ + lap (d*g) x)
  have cu2 : ContDiff ℝ 2 u := cu.of_le (by norm_num)
  have cd2 : ContDiff ℝ 2 d := cd.of_le (by norm_num)
  have cf2 : ContDiff ℝ 2 f := cf.of_le (by norm_num)
  have cg2 : ContDiff ℝ 2 g := cg.of_le (by norm_num)
  have eq : lap v = fun x => s x * s x * lap u x + d x * s x * (6 * g x) +
      d x * d x * R x := by
    funext x
    have a : ContDiff ℝ 2 ((d*d)*f) := (cd2.mul cd2).mul cf2
    have b : ContDiff ℝ 2 ((d*d)*(d*g)) := (cd2.mul cd2).mul (cd2.mul cg2)
    rw [show v = u + (d*d)*f + (d*d)*(d*g) from rfl,
      lap_add (f := u + (d*d)*f) (cu2.add a) b,lap_add cu2 a,lap_square cd2 cf2,
      lap_cube cd2 cg2]
    simp only [s,R,g,f,q]
    ring
  have gg : ContDiff ℝ 1 (gradient g) := grad_reg (cg.of_le (by norm_num))
  have lf : ContDiff ℝ 1 (lap f) := lap_reg (cf.of_le (by norm_num))
  have lp : ContDiff ℝ 1 (lap (d*g)) := lap_reg ((cd5.mul cg).of_le (by norm_num))
  have cr : ContDiff ℝ 1 R :=
    lf.add ((((contDiff_const.mul (dl.of_le (by norm_num))).mul (cg.of_le (by norm_num))).add
      (contDiff_const.mul ((gl.of_le (by norm_num)).inner ℝ gg))).add lp)
  intro x hx nx
  have sx : s x = 0 := by simp [s,q,nx]
  have ds : Differentiable ℝ s := (cq.differentiable (by norm_num)).sub_const _
  have dd := cd.differentiable (by norm_num)
  have r := ((zero_product ds ds (ul.differentiable (by norm_num)) sx sx).add
    (zero_product dd ds (differentiable_const (6:ℝ) |>.mul
      (cg.differentiable (by norm_num))) hx sx)).add (zero_product dd dd
        (cr.differentiable one_ne_zero) hx hx)
  rw [eq]
  exact ⟨by simp [sx,hx],by simpa only [add_zero] using! r.fderiv⟩

end Persist.GraphJet
end PlasmaLean.Circular.Construction.Flow

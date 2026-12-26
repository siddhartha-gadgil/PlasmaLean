/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphJetQuartic

/-! # Boundary correction through two derivatives of the Laplacian -/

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


/-- The residual is cubic in the two defects d and s = |∇d|² − 1. The coefficients
use truncated reciprocals so no lower bound on |∇d| away from the face is required. -/
theorem correct_two (cu : ContDiff ℝ 8 u) (cd : ContDiff ℝ 8 d) :
    ∃ v : Space → ℝ, ContDiff ℝ 4 v ∧
      (∀ x, d x = 0 → v x = u x ∧ gradient v x = gradient u x) ∧
      ∀ x, d x = 0 → ‖gradient d x‖ = 1 → Vanishing x (lap v) := by
  let s := fun x => ⟪gradient d x,gradient d x⟫ - 1
  let f := fun x => (s x - 1 - s x * s x) * lap u x / 2
  let B := fun x => 2 * lap d x * f x + 4 * ⟪gradient d x,gradient f x⟫
  let g := fun x => (s x - 1) * B x / 6
  let R := fun x => lap f x + (3 * lap d x * g x + 6 * ⟪gradient d x,gradient g x⟫)
  let h := fun x => -R x / 12
  let v := u + (d*d)*f + (d*d)*(d*g) + (d*d)*(d*(d*h))
  have gl : ContDiff ℝ 6 (gradient d) := grad_reg (cd.of_le (by norm_num))
  have dl : ContDiff ℝ 6 (lap d) := lap_reg (by norm_num; exact cd)
  have ul : ContDiff ℝ 6 (lap u) := lap_reg (by norm_num; exact cu)
  have cs : ContDiff ℝ 6 s := (gl.inner ℝ gl).sub contDiff_const
  have cf : ContDiff ℝ 6 f :=
    ((((cs.sub contDiff_const).sub (cs.mul cs)).mul ul).div_const _)
  have gf : ContDiff ℝ 5 (gradient f) := grad_reg (by norm_num; exact cf)
  have cb : ContDiff ℝ 5 B :=
    ((contDiff_const.mul (dl.of_le (by norm_num))).mul (cf.of_le (by norm_num))).add
      (contDiff_const.mul ((gl.of_le (by norm_num)).inner ℝ gf))
  have cg : ContDiff ℝ 5 g :=
    (((cs.of_le (by norm_num)).sub contDiff_const).mul cb).div_const _
  have gg : ContDiff ℝ 4 (gradient g) := grad_reg (by norm_num; exact cg)
  have lf : ContDiff ℝ 4 (lap f) := lap_reg (by norm_num; exact cf)
  have cr : ContDiff ℝ 4 R :=
    lf.add (((contDiff_const.mul (dl.of_le (by norm_num))).mul (cg.of_le (by norm_num))).add
      (contDiff_const.mul ((gl.of_le (by norm_num)).inner ℝ gg)))
  have ch : ContDiff ℝ 4 h := cr.neg.div_const _
  have cd4 : ContDiff ℝ 4 d := cd.of_le (by norm_num)
  have cv : ContDiff ℝ 4 v :=
    (((cu.of_le (by norm_num)).add ((cd4.mul cd4).mul (cf.of_le (by norm_num)))).add
      ((cd4.mul cd4).mul (cd4.mul (cg.of_le (by norm_num))))).add
      ((cd4.mul cd4).mul (cd4.mul (cd4.mul ch)))
  refine ⟨v,cv,?_,?_⟩
  · intro x hx
    have dd := cd.differentiable (by norm_num)
    have df := cf.differentiable (by norm_num)
    have dg := cg.differentiable (by norm_num)
    have dh := ch.differentiable (by norm_num)
    have dv : HasFDerivAt v (fderiv ℝ u x) x := by
      have e := ((((cu.differentiable (by norm_num) x).hasFDerivAt).add
        (zero_product dd dd df hx hx)).add (zero_product dd dd (dd.mul dg) hx hx)).add
          (zero_product dd dd (dd.mul (dd.mul dh)) hx hx)
      rw [add_zero,add_zero,add_zero] at e
      exact e
    exact ⟨by simp [v,hx],by simp only [_root_.gradient,dv.fderiv]⟩
  let T := fun x => lap g x + (4 * lap d x * h x +
    8 * ⟪gradient d x,gradient h x⟫ + d x * lap h x)
  have cu2 : ContDiff ℝ 2 u := cu.of_le (by norm_num)
  have cd2 : ContDiff ℝ 2 d := cd.of_le (by norm_num)
  have cf2 : ContDiff ℝ 2 f := cf.of_le (by norm_num)
  have cg2 : ContDiff ℝ 2 g := cg.of_le (by norm_num)
  have ch2 : ContDiff ℝ 2 h := ch.of_le (by norm_num)
  have eq : lap v = (s*s)*(s*(-lap u)) + (s*s)*(d*B) +
      (d*d)*(s*(-R)) + (d*d)*(d*T) := by
    funext x
    have a : ContDiff ℝ 2 ((d*d)*f) := (cd2.mul cd2).mul cf2
    have b : ContDiff ℝ 2 ((d*d)*(d*g)) := (cd2.mul cd2).mul (cd2.mul cg2)
    have c : ContDiff ℝ 2 ((d*d)*(d*(d*h))) := (cd2.mul cd2).mul (cd2.mul (cd2.mul ch2))
    unfold v
    rw [lap_add (f := u + (d*d)*f + (d*d)*(d*g)) ((cu2.add a).add b) c,
      lap_add (f := u + (d*d)*f) (cu2.add a) b,lap_add cu2 a,lap_square cd2 cf2,
      lap_cube cd2 cg2,lap_mul cd2 cg2,lap_four cd2 ch2]
    simp only [Pi.add_apply,Pi.mul_apply,Pi.neg_apply,T,h,R,g,B,f,s]
    ring
  have gh : ContDiff ℝ 2 (gradient h) := grad_reg (ch.of_le (by norm_num))
  have lg : ContDiff ℝ 2 (lap g) := lap_reg (cg.of_le (by norm_num))
  have lh : ContDiff ℝ 2 (lap h) := lap_reg (by norm_num; exact ch)
  have ct : ContDiff ℝ 2 T :=
    lg.add ((((contDiff_const.mul (dl.of_le (by norm_num))).mul ch2).add
      (contDiff_const.mul ((gl.of_le (by norm_num)).inner ℝ gh))).add (cd2.mul lh))
  have cs2 : ContDiff ℝ 2 s := cs.of_le (by norm_num)
  intro x hx nx
  have sx : s x = 0 := by simp [s,nx]
  rw [eq]
  exact (((vanishing_three cs2 cs2 (cs2.mul (ul.of_le (by norm_num)).neg) sx sx
    (by simp [sx])).add
    (vanishing_three cs2 cs2 (cd2.mul (cb.of_le (by norm_num))) sx sx (by simp [hx]))).add
    (vanishing_three cd2 cd2 (cs2.mul (cr.of_le (by norm_num)).neg) hx hx (by simp [sx]))).add
    (vanishing_three cd2 cd2 (cd2.mul ct) hx hx (by simp [hx]))

end Persist.GraphJet
end PlasmaLean.Circular.Construction.Flow

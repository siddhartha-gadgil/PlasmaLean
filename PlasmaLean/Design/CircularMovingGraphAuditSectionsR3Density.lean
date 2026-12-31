/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSectionsR3Wide

/-! # Positive analytic density at the sources and images of the closed strip -/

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

/-- The pullback of magnetic flux up to a single nonzero constant. -/
def area (p : Poly) (C : Plane → Plane) (x : Plane) :=
  weight p (C x) * (fderiv ℝ C x).det

def density (p : Poly) (C : Plane → Plane) (x : Plane) :=
  area p C (0,3) * area p C x

theorem Wide.density (w : Wide F A B τ s e E)
    (ha : 0 < A) (hb : 0 < B) (hs : s ≠ 0) :
    let C := coords e A B s
    let ρ := SectionAudit.density p C
    let T := twistStep τ s E
    AnalyticOnNhd ℝ ρ larger ∧ (∀ x ∈ larger, 0 < ρ x) ∧
      Function.Periodic ρ ((2*π,0) : Plane) ∧
      ∀ x : Plane, x.2 ∈ Icc 1 5 → ρ (T x) * (fderiv ℝ T x).det = ρ x := by
  intro C ρ T
  let D := area p C
  have a : AnalyticOnNhd ℝ D larger := by
    intro x hx
    have hi := Ioo_subset_Icc_self hx.2
    have c := w.coord_analytic (x := x) hi
    have sol := (w.regular x hi).2.2.2.2.self_of_nhds
    have pos : 0 < 1+(C x).1 := by
      have r := (sol.2 0 ⟨neg_nonpos.mpr two_pi_pos.le,two_pi_pos.le⟩).2.1
      rw [sol.1] at r
      exact r
    exact ((weight_analytic (p := p) pos).comp c).mul (analytic_det c)
  have n (x : Plane) (hx : x ∈ larger) : D x ≠ 0 := by
    have hi := Ioo_subset_Icc_self hx.2
    exact mul_ne_zero (w.regular x hi).2.2.1.ne' (w.coord_det ha hb hs hi)
  have cv : Convex ℝ larger := convex_univ.prod (convex_Ioo _ _)
  have cd : ContinuousOn D larger := fun x hx => (a x hx).continuousAt.continuousWithinAt
  let q : Plane := (0,3)
  have mq : q ∈ larger := ⟨trivial,by norm_num [q]⟩
  refine ⟨fun x hx => analyticAt_const.mul (a x hx),?_,?_,?_⟩
  · intro x hx
    rcases (n q mq).lt_or_gt with i|i <;> rcases (n x hx).lt_or_gt with j|j
    · exact mul_pos_of_neg_of_neg i j
    · obtain ⟨y,hy,r⟩ := cv.isPreconnected.intermediate_value mq hx cd ⟨i.le,j.le⟩
      exact (n y hy r).elim
    · obtain ⟨y,hy,r⟩ := cv.isPreconnected.intermediate_value hx mq cd ⟨j.le,i.le⟩
      exact (n y hy r).elim
    · exact mul_pos i j
  · have per : Function.Periodic C ((2*π,0) : Plane) := by
      intro x
      rw [show x + ((2*π,0) : Plane) = (x.1+2*π,x.2) by ext <;> simp,show C = coords e A B s from rfl,
        coords,coords]
      exact congrArg (fun v : Plane => e.symm (s • v)) (polar_period A B x)
    intro x
    apply congrArg (D q * ·)
    unfold area
    rw [per x,← fderiv_comp_add_right,show (fun z => C (z+((2*π,0) : Plane))) = C from funext per]
  intro x hx
  have hi := room' hx
  have reg := w.regular x hi
  have dt := (w.analytic ha hb hs x ⟨trivial,room hx⟩).differentiableAt
  have eq : F.returnMap ∘ C =ᶠ[𝓝 x] C ∘ T := by
    have nh : univ ×ˢ Icc (1/2:ℝ) 6 ∈ 𝓝 x :=
      prod_mem_nhds univ_mem (Icc_mem_nhds (room hx).1 (room hx).2)
    filter_upwards [nh] with y hy
    obtain ⟨_,mem,_,val⟩ := w.rep y hy.2
    exact (e.left_inv mem).symm.trans (congrArg e.symm val)
  have law := det_pullback eq (F.return_analytic _ reg.inside).differentiableAt
    (w.coord_analytic hi).differentiableAt dt
    (w.coord_analytic (Ioo_subset_Icc_self (w.image x hx).2)).differentiableAt
  have same : F.returnMap (C x) = C (T x) := eq.self_of_nhds
  have mag : weight p (F.returnMap (C x)) * (fderiv ℝ F.returnMap (C x)).det =
      weight p (C x) := reg.2.2.2.1
  change D q * D (T x) * _ = D q * D x
  rw [mul_assoc]
  apply congrArg (D q * ·)
  unfold D area
  rw [mul_assoc,← law,← same,← mul_assoc,mag]

end SectionAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

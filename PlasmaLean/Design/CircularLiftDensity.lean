/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularDensityFrame
public import PlasmaLean.Design.CircularSectionDet
public import PlasmaLean.Design.CircularWeightAnalytic

/-! # The magnetic section density in the same lifted coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace SectionLift

variable {p : Poly} {F : Flow p (2*π)} {A B τ s : ℝ} {Z : ℝ → Plane}
    (l : SectionLift F A B τ s Z)

theorem conjugate {x : Plane} (hx : x ∈ actionStrip) :
    F.returnMap ∘ l.coord =ᶠ[𝓝 x] l.coord ∘ twistStep τ s l.E := by
  have nh : univ ×ˢ Icc (1:ℝ) 5 ∈ 𝓝 x :=
    prod_mem_nhds univ_mem (Icc_mem_nhds hx.2.1 hx.2.2)
  filter_upwards [nh] with y hy
  obtain ⟨_,mem,_,eq⟩ := l.rep y hy.2
  exact (l.e.left_inv mem).symm.trans (congrArg l.e.symm eq)

theorem density (ha : 0 < A) (hb : 0 < B) (ht : τ ≠ 0) (hs : s ≠ 0) :
    Nonempty (PreservedDensity (twistStep τ s l.E)) := by
  let D := fun x => weight p (l.coord x) * (fderiv ℝ l.coord x).det
  apply normalize_density D
  · intro x hx
    have hi := Ioo_subset_Icc_self hx.2
    have c := l.coord_analytic (x := x) hi
    have sol := (l.regular x hi).2.2.2.2.self_of_nhds
    have pos : 0 < 1+(l.coord x).1 := by
      have r := (sol.2 0 ⟨neg_nonpos.mpr two_pi_pos.le,two_pi_pos.le⟩).2.1
      rw [sol.1] at r
      exact r
    exact ((weight_analytic (p := p) pos).comp c).mul (analytic_det c)
  · intro x hx
    have hi := Ioo_subset_Icc_self hx.2
    exact mul_ne_zero (l.regular x hi).2.2.1.ne' (l.coord_det ha hb hs hi)
  · have per : Function.Periodic l.coord ((2*π,0) : Plane) := by
      intro x
      rw [show x + ((2*π,0) : Plane) = (x.1+2*π,x.2) by ext <;> simp,coord,coord]
      exact congrArg (fun v : Plane => l.e.symm (s • v)) (polar_period A B x)
    intro x
    unfold D
    rw [per x,← fderiv_comp_add_right,show (fun z => l.coord (z+((2*π,0) : Plane))) = l.coord from funext per]
  intro x hx hy
  have hi := Ioo_subset_Icc_self hx.2
  have reg := l.regular x hi
  have eq := l.conjugate hx
  have dt : DifferentiableAt ℝ (twistStep τ s l.E) x := by
    have a := (l.error_analytic ha hb ht hs x hx).differentiableAt
    unfold twistStep
    fun_prop
  have law := det_pullback eq (F.return_analytic _ reg.inside).differentiableAt
    (l.coord_analytic hi).differentiableAt dt
    (l.coord_analytic (Ioo_subset_Icc_self hy.2)).differentiableAt
  have same : F.returnMap (l.coord x) = l.coord (twistStep τ s l.E x) := eq.self_of_nhds
  have mag : weight p (F.returnMap (l.coord x)) * (fderiv ℝ F.returnMap (l.coord x)).det =
      weight p (l.coord x) := reg.2.2.2.1
  unfold D
  rw [mul_assoc,← law,← same,← mul_assoc,mag]

end SectionLift

end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceAgreement

/-! # Classical divergence of the magnetic and pressure stress -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical
namespace Mollifier
variable {τ β : ℝ} {v : Device τ β} {r R M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
open InnerProductSpace
variable {x : Space} {w L : ℝ}
open Forms
namespace Residual
variable {n X Y Z : Space} {p : ℝ}
variable {O : Set Space} {b : Surface O} {d g : Space → ℝ}
variable {A B : Space → Space} {μ : Measure Space}
variable {P : Profiles J}


/-- A row of the symmetric stress in magnetic units. -/
def row (s : ℝ) (Y e : Space) := (s + (2:ℝ)⁻¹ * ⟪Y,Y⟫) • e - ⟪e,Y⟫ • Y

theorem row_symm (s : ℝ) (Y e z : Space) : ⟪row s Y e,z⟫ = ⟪e,row s Y z⟫ := by
  simp only [row,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm z Y]
  ring

theorem row_diff {s : Space → ℝ} (a : ContDiffAt ℝ 1 s x) (b : ContDiffAt ℝ 1 B x)
    (e : Space) : ContDiffAt ℝ 1 (fun y => row (s y) (B y) e) x :=
  ((a.add (contDiffAt_const.mul (b.inner ℝ b))).smul contDiffAt_const).sub
    ((contDiffAt_const.inner ℝ b).smul b)

theorem curl_form (L : Space →L[ℝ] Space) (u v : Space) :
    ⟪cross (curlOp L) u,v⟫ = ⟪L u,v⟫ - ⟪L v,u⟫ := by
  have a (w : Space) : L w =
      w 0 • L (coordVec 0) + w 1 • L (coordVec 1) + w 2 • L (coordVec 2) := by
    have h : w = w 0 • coordVec 0 + w 1 • coordVec 1 + w 2 • coordVec 2 := by
      ext i
      fin_cases i <;> simp [coordVec]
    conv_lhs => rw [h]
    simp
  rw [a u,a v]
  simp [curlOp,PiLp.inner_apply,Fin.sum_univ_three,cross,crossProduct]
  ring

theorem row_div {s : Space → ℝ} (a : DifferentiableAt ℝ s x)
    (b : DifferentiableAt ℝ B x) (h : fieldDiv B x = 0) (e : Space) :
    fieldDiv (fun y => row (s y) (B y) e) x =
      ⟪gradient s x - cross (fieldCurl B x) (B x),e⟫ := by
  let V : Space → Space := fun _ => e
  let f : Space → ℝ := fun y => s y + (2:ℝ)⁻¹ * ⟪B y,B y⟫
  let g : Space → ℝ := fun y => ⟪V y,B y⟫
  have cv : DifferentiableAt ℝ V x := differentiableAt_const _
  have cf : DifferentiableAt ℝ f x := a.add ((b.inner ℝ b).const_mul _)
  have cg : DifferentiableAt ℝ g x := cv.inner ℝ b
  have dv : fieldDiv V x = 0 := by simp [V,fieldDiv,divOp]
  have j : fderiv ℝ f x e = fderiv ℝ s x e + ⟪fderiv ℝ B x e,B x⟫ := by
    unfold f
    erw [fderiv_add a ((b.inner ℝ b).const_mul (2:ℝ)⁻¹)]
    rw [fderiv_const_mul (b.inner ℝ b),add_apply,smul_apply,smul_eq_mul,
      fderiv_inner_apply ℝ b b,real_inner_comm (B x)]
    ring
  have i : fderiv ℝ g x (B x) = ⟪fderiv ℝ B x (B x),e⟫ := by
    unfold g
    rw [fderiv_inner_apply ℝ cv b]
    simp [V,real_inner_comm e]
  change fieldDiv ((fun y => f y • V y) - (fun y => g y • B y)) x = _
  erw [fieldDiv,fderiv_sub (cf.smul cv) (cg.smul b),divOp_sub,← fieldDiv,← fieldDiv,
    fieldDiv_smul cf cv,fieldDiv_smul cg b,h,dv,QSRank.along,QSRank.along,
    show V x = e from rfl,j,i,inner_sub_left,inner_gradient_left,fieldCurl,curl_form]
  ring

def stress (J : Gaps u) (r : ℝ) (x : Space) := row (J.pressure r x) (field v r x)

theorem Tubes.divergence (t : Tubes P r) (m : x ∈ closure v.W) (e : Space) :
    fieldDiv (fun y => stress J r y e) x = ⟪P.total r x,e⟫ := by
  rw [t.agreement m]
  obtain ⟨a,b,_⟩ := vessel_field t.positive m
  exact row_div ((pressure_smooth J t.positive).differentiable (by simp) x)
    (a.differentiableAt one_ne_zero) b e

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

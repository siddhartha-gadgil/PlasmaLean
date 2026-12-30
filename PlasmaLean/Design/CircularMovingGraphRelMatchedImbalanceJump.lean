/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedDeviceRealize

/-! # Exact pressure jump cancellation before averaging -/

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
variable {n X Y Z : Space} {p t : ℝ}


/-- Inward normal, inner and outer traces of the total field and drop
in kinetic units of the scalar pressure from inside to outside. -/
structure Contact (n X Y : Space) (p : ℝ) : Prop where
  unit : ‖n‖ = 1
  first : ⟪X,n⟫ = 0
  last : ⟪Y,n⟫ = 0
  drop : ‖Y‖^2 - ‖X‖^2 = 2*p

theorem triple (n D Z : Space) :
    cross (cross n D) Z = ⟪Z,n⟫ • D - ⟪Z,D⟫ • n := by
  ext i
  fin_cases i <;> simp [PiLp.inner_apply,Fin.sum_univ_three,cross,crossProduct] <;> ring

theorem Contact.cancellation (h : Contact n X Y p) (t : ℝ) :
    cross (cross n (X-Y)) (Y+t • (X-Y)) = (p+(1/2-t)*‖X-Y‖^2) • n := by
  rw [triple,inner_add_left,real_inner_smul_left,inner_sub_left,h.last,h.first,
    sub_zero,mul_zero,add_zero,zero_smul,zero_sub,← neg_smul]
  congr 1
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_comm X Y,norm_sub_sq_real]
  linarith [h.drop]

theorem Contact.remainder (h : Contact n X Y p) (t g : ℝ) (Z : Space) :
    (p+(1/2-t)*g) • n - cross (cross n (X-Y)) Z =
      ((1/2-t)*(g-‖X-Y‖^2)) • n -
        cross (cross n (X-Y)) (Z-(Y+t • (X-Y))) := by
  rw [← crossBilinear_apply _ (Z-_),map_sub,crossBilinear_apply,crossBilinear_apply,
    h.cancellation]
  module

private theorem scaled {l p q : ℝ} {X Y : Space}
    (hl : 0 < l) (hp : pulsePermeability * p = q)
    (e : ‖Y‖^2 - ‖X‖^2 = 2 * (pulsePermeability * p / l^2)) :
    ‖l • Y‖^2 - ‖l • X‖^2 = 2*q := by
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hl.le,mul_pow,mul_pow,← mul_sub,e,hp]
  field_simp

theorem first (u : Traces v) (h : x ∈ frontier (inside v)) :
    Contact (gradient u.f x) (v.v.F x) (v.v.G x) (32-28.8) := by
  rw [u.first.front] at h
  obtain ⟨z,rfl⟩ := h
  have t := PlanarCap.tangential v.wall z
  rw [u.first.normal]
  refine ⟨(innerFace v).unit z,t.2.1,t.2.2.1,?_⟩
  change ‖v.v.G (movedPoint v.Ψ v.i z)‖^2 - ‖v.v.F (movedPoint v.Ψ v.i z)‖^2 = _
  rw [v.wall.first,v.v.trace₁,v.v.trace₂]
  exact scaled v.wall.pressure.1 (by norm_num [pulsePermeability,Mild.Pulse.Spatial.pressureUnit,Fusion.keV])
    (v.wall.pressure.2.2.2.1 z)

theorem last (u : Traces v) (h : x ∈ frontier (outsideRegion v)) :
    Contact (gradient u.g x) (v.v.G x) ((v.H+v.v.correction.Y) x) 28.8 := by
  rw [u.last.front] at h
  obtain ⟨z,rfl⟩ := h
  have t := PlanarCap.tangential v.wall z
  rw [u.last.normal]
  refine ⟨(outerFace v).unit z,t.2.2.2.1,t.2.2.2.2,?_⟩
  obtain ⟨Ω,vac,sub,ej⟩ := v.wall.pressure.2.2.1
  have ev (x : ↥v.K) : jetValue v.j x = v.H x := by rw [ej,jetValue_vacuum vac sub]
  have eq := v.v.trace₄ z
  rw [ev] at eq
  change ‖(v.H+v.v.correction.Y) (movedPoint v.Ψ v.o z)‖^2 -
    ‖v.v.G (movedPoint v.Ψ v.o z)‖^2 = _
  rw [v.wall.last,Pi.add_apply,eq,v.v.trace₃]
  exact scaled v.wall.pressure.1 (by norm_num [pulsePermeability,Mild.Pulse.Spatial.pressureUnit,Fusion.keV])
    (v.wall.pressure.2.2.2.2 z)

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

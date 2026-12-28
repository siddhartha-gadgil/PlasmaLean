/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarColumns

/-! # Nonzero frozen current response at every corrected device -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Vacuum Forms Stress CoilControl CoilControl.SmoothBoundary
open PhaseData CurvedFace Fields.QSRank Design.RationalStellarator
variable {Ψ : Space ≃ₜ Space} {i : CurvedFace} {R z : ℝ → ℝ → ℝ}
    {B F : Space → Space} {U D : Set Space} {σ : ℝ}

variable {τ b c t e : ℝ} (d : Device τ b)
    (x : Rel.Kernel.Zone d.a c 1) (y : Rel.Kernel.Zone d.a c 0.9)

private theorem normal_zero (r : RegularMove Ψ) (m : movedPoint Ψ i = torusMap R z)
    (q : AnglePoint) (h : ∃ u, fderiv ℝ (torusMap R z) q u = B (torusMap R z q)) :
    components Ψ i B q 2 = 0 := by
  change ⟪B (movedPoint Ψ i q),-movedNormal Ψ i q⟫ = 0
  rw [m,inner_neg_right,r.tangent_perp i (congrFun m) q h,neg_zero]

/-- The four inputs to the planar Riemann fan are purely tangential. -/
theorem tangential (q : AnglePoint) :
    components d.Ψ d.i d.v.F q 2 = 0 ∧ components d.Ψ d.i d.v.G q 2 = 0 ∧
    components d.Ψ d.o d.v.G q 2 = 0 ∧ components d.Ψ d.o (d.H + d.v.correction.Y) q 2 = 0 := by
  refine ⟨normal_zero d.wall.reg d.wall.first q ?_,normal_zero d.wall.reg d.wall.first q ?_,
    normal_zero d.wall.reg d.wall.last q ?_,normal_zero d.wall.reg d.wall.last q ?_⟩
  · rw [d.v.trace₁]; exact d.v.tangent₁ q
  · rw [d.v.trace₂]; exact d.v.tangent₂ q
  · rw [d.v.trace₃]; exact d.v.tangent₃ q
  obtain ⟨Ω,vac,sub,ej⟩ := d.wall.pressure.2.2.1
  have ev (x : ↥d.K) : jetValue d.j x = d.H x := by rw [ej,jetValue_vacuum vac sub]
  have k := d.v.trace₄ q
  rw [ev] at k
  rw [Pi.add_apply,k]
  exact d.v.tangent₄ q

/-- The two shell responses cancel on each poloidal cut. What remains
is a signed, strictly nonzero core coefficient times the square of time.
This is a statement about the free-streaming, source-free impulse only. -/
theorem launch_signed (o : Oriented d.Ψ d.i (torusMap d.v.R d.v.z) σ)
    (he : e ≠ 0) (ht : 0 < t) (φ : ℝ) :
    launchImpulse d x y e t φ =
      t^2/4 * total x e * (-σ * Stress.meridional (torusMap d.v.R d.v.z) d.v.G φ) ∧
    launchImpulse d x y e t φ ≠ 0 := by
  obtain ⟨ρ,u⟩ := oriented d.wall.reg d.o d.wall.last
  have a := d.v.dom.inner
  have b := d.v.dom.outer
  have ri := read_column a d.wall.first o (B := d.v.F) φ (fun q =>
    d.v.coreVac.contDiffOn.continuousOn.continuousAt
      (d.v.coreVac.isOpen.mem_nhds (d.v.dom.inside (mem_range_self q)).1))
  have si := read_column a d.wall.first o (B := d.v.G) φ (fun q =>
    d.v.shellVac.contDiffOn.continuousOn.continuousAt
      (d.v.shellVac.isOpen.mem_nhds (d.v.dom.inside (mem_range_self q)).2))
  have so := read_column b d.wall.last u (B := d.v.G) φ (fun q =>
    d.v.shellVac.contDiffOn.continuousOn.continuousAt
      (d.v.shellVac.isOpen.mem_nhds (d.v.dom.outside (mem_range_self q)).1))
  have ro := read_column b d.wall.last u (B := d.H + d.v.correction.Y) φ
    (fun _ => (d.field_continuous.add d.v.correction.cy.continuous).continuousAt)
  have zn : Stress.meridional (torusMap d.v.R d.v.z) d.v.G φ ≠ 0 := by
    intro h
    have z := (d.inner φ).1
    rw [h,zero_div,abs_zero] at z
    exact (lt_irrefl _ z)
  rw [launch_eq d x y e ht.le,← column_period a d.wall.first o]
  apply remaining x y he ht ri si so ro
  · rw [column_period a d.wall.first o,core_zero d.wall,mul_zero]
  · have z : Stress.meridional (torusMap d.v.S d.v.w) (d.H + d.v.correction.Y) φ = 0 := d.outer φ
    rw [column_period b d.wall.last u,z,mul_zero]
  · rw [column_period a d.wall.first o,column_period b d.wall.last u,neg_mul,neg_mul,
      signed_match d.wall o u φ φ]
  · rw [column_period a d.wall.first o]
    exact mul_ne_zero (neg_ne_zero.mpr o.nz) zn

/-- With no orientation hypothesis, the response magnitude is determined
by the core inverse-energy moment and the measured poloidal period. -/
theorem launch_nonzero (he : e ≠ 0) (ht : 0 < t) (φ : ℝ) :
    |launchImpulse d x y e t φ| =
      t^2/4 * total x e * |Stress.meridional (torusMap d.v.R d.v.z) d.v.G φ| ∧
    launchImpulse d x y e t φ ≠ 0 := by
  obtain ⟨σ,o⟩ := oriented d.wall.reg d.i d.wall.first
  obtain ⟨h,n⟩ := launch_signed d x y o he ht φ
  refine ⟨?_,n⟩
  have z := total_pos x he
  rw [h,abs_mul,abs_of_pos (by positivity),abs_mul,abs_neg,o.1,one_mul]

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

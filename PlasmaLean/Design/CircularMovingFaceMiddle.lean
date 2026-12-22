/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFacePairing

/-! # Annular traces in the two straight charts of the middle field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open CoilControl Module
open scoped RealInnerProductSpace

theorem tangent_of_normal_zero {D : Plane →L[ℝ] Space} (inj : Function.Injective D)
    {n v : Space} (unit : ‖n‖ = 1) (normal : ∀ x, ⟪D x,n⟫ = 0)
    (zero : ⟪v,n⟫ = 0) : ∃ w, D w = v := by
  let L := D.toLinearMap.range
  have h : finrank ℝ Lᗮ = 1 := by
    have e := L.finrank_add_finrank_orthogonal
    have d : finrank ℝ L = finrank ℝ Plane := LinearMap.finrank_range_of_inj inj
    rw [d] at e
    have two : finrank ℝ Plane = 2 := by
      change finrank ℝ (ℝ × ℝ) = 2
      simp [Module.finrank_prod]
    simp [two, Space] at e
    exact Nat.add_left_cancel (show 2 + finrank ℝ Lᗮ = 2 + 1 from e)
  have mem : n ∈ Lᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨p,rfl⟩
    exact normal p
  let b : Lᗮ := ⟨n,mem⟩
  have nz : b ≠ 0 := by
    intro e
    have f : n = 0 := congrArg Subtype.val e
    simp [f] at unit
  have s := (finrank_eq_one_iff_of_ne_zero b nz).mp h
  change v ∈ L
  rw [← L.orthogonal_orthogonal,Submodule.mem_orthogonal]
  intro w hw
  have hw' : (⟨w,hw⟩ : Lᗮ) ∈ Submodule.span ℝ {b} := by rw [s]; trivial
  obtain ⟨r,eq⟩ := Submodule.mem_span_singleton.mp hw'
  have E : r • n = w := congrArg Subtype.val eq
  rw [← E,real_inner_smul_left,real_inner_comm,zero,mul_zero]

namespace MarkedSeed

variable {K G : Map3} {ν β : ℝ} (a : MarkedSeed K G ν β)

def clock (q : Plane) := (a.vel q).choose

theorem clock_pos (q : Plane) : 0 < a.clock q := (a.vel q).choose_spec.1

theorem row_pair (B : Space → Space) (q : Plane) :
    ⟪B (K q),fderiv ℝ K q (ν,1)⟫ = a.clock q * ⟪B (K q),G q⟫ := by
  rw [(a.vel q).choose_spec.2,real_inner_smul_right]
  rfl

end MarkedSeed

namespace CurvedFace
variable {Y : Type*} {K G : Map3} {ν β : ℝ} (i : CurvedFace)

/-- A physical pressure response in the middle chart, normalized by its clock.
The potential need only be differentiable at the outer face. -/
def middle_trace {Ω U : Set Space} (a : MarkedSeed K G ν β)
    {row : Y → Label} {res : Y} {g : Label} (cg : ContDiff ℝ 2 g)
    (ga : ∀ x y, g (x+2*π,y) = g (x,y)) (gu : ∀ x y, g (x,y+2*π) = g (x,y))
    {B : Space → Space} (variation : AnnularVariation Ω U K B)
    (inside : range i.toTestFace.map ⊆ closure Ω)
    {φ : Space → ℝ} (dφ : ∀ q, DifferentiableAt ℝ φ (K q))
    (pot : ∀ q, B (K q) = gradient φ (K q))
    {N : Map3} (unit : ∀ q, ‖N q‖ = 1) (normal : ∀ q w, ⟪fderiv ℝ K q w,N q⟫ = 0)
    (fixed : ∀ q, ⟪B (K q),N q⟫ = 0)
    (pressure : ∀ q, ⟪B (K q),G q⟫ = row res q)
    (neumann : ∀ q, fderiv ℝ (i.fluxWeight*g) q (i.ω,1) =
      i.area q * ⟪B (i.toTestFace.map q),i.N q⟫)
    {v : Label} (cv : ContDiff ℝ 1 v)
    (va : ∀ x y, v (x+2*π,y) = v (x,y)) (vu : ∀ x y, v (x,y+2*π) = v (x,y))
    {C : Space → Space} (pull : ∀ q, torusForm C i.R i.z q = longitudeControl v q) :
    MiddleTrace Ω U i.toTestFace.map K i.ω ν (fun y q => a.clock q * row y q) res g
      (i.pressureResponse g C) := by
  obtain ⟨cw,wa,wu⟩ := i.weighted cg ga gu
  refine ⟨B,variation,fun q => inside (mem_range_self q),φ ∘ K,
    fun q => (dφ q).comp q (a.ak q trivial).differentiableAt,?_,?_,?_,?_,?_,
    i.fluxWeight*g,i.fluxWeight,fun _ => rfl,i.fluxWeight_pos,cw.differentiable (by norm_num),wa,wu,
    fun q => i.area q • i.N q,?_,v,cv,va,vu,i.response_longitude g v C pull⟩
  · simp only [Function.comp_apply,a.kx,implies_true]
  · simp only [Function.comp_apply,a.ku,implies_true]
  · intro q w
    rw [fderiv_comp q (dφ q) (a.ak q trivial).differentiableAt,pot,inner_gradient_left]
    rfl
  · exact fun q => tangent_of_normal_zero (a.imm q) (unit q) (normal q) (fixed q)
  · intro q
    rw [a.row_pair,pressure]
  · intro q
    rw [real_inner_smul_right,neumann]

end CurvedFace
end Persist
end PlasmaLean.Circular.Construction.Flow

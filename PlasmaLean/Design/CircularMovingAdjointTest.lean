/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingShapeSymmetryTrace
public import PlasmaLean.Design.CircularMovingStackIncident

/-! # Testing the outer shape field directly against exterior dipole moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

variable (i : CurvedFace)

open CoilControl
open scoped RealInnerProductSpace

open PhaseData

variable {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}
  {V : Submodule ℝ (Jet K n)}

variable {X₁ X₂ Y₁ Y₂ : Type*}
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]

variable [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace Y₁] [CompleteSpace Y₂]



open SmoothBoundary

theorem adjoint_formula (o : CurvedFace) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core o.R o.z) (cp : IsCompact (closure (core o.R o.z)))
    {g : Label} (cg : ContDiff ℝ 2 g) (pg : SmoothBoundary.Periodic g)
    (a : HarmonicSide (core o.R o.z)ᶜ) (ma : MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ))
    (tr : ShapeTrace o o.Y g a.Y) {y u v : Space} (c : Correction o μ y u v)
    (hy : y ∈ (closure (core o.R o.z))ᶜ) :
    o.pressureResponse g (dipole μ y u v + c.b.Y) =
      μ/4 * Newtonian.mass * ⟪a.Y y,cross u v⟫ := by
  obtain ⟨cw,wa,wu⟩ := o.weighted cg pg.first pg.second
  have ev := c.evaluate oo axis cp a ma (Newtonian.represents o oo axis cp a ma) hy
  rw [tr.outer_flux] at ev
  have r : SmoothBoundary.cell ((o.fluxWeight*g) * SmoothBoundary.along o.ω c.potential) =
      o.pressureResponse g (dipole μ y u v + c.b.Y) := o.response_test g _ _ c.pull
  rw [← r, SmoothBoundary.parts (cw.of_le (by norm_num)) ⟨wa,wu⟩
    c.regular.1 c.regular.2 o.ω,ev]
  ring

theorem adjoint_test (o : CurvedFace) (oo : o.Outward (core o.R o.z))
    (cover : core o.R o.z ⊆ K) (small : ∀ x ∈ K, Metric.infDist x mirrorAxis < 1)
    (hp : 0 < μ) {g : Label} (cg : ContDiff ℝ 2 g)
    (ga : ∀ x y, g (x+2*π,y) = g (x,y)) (gu : ∀ x y, g (x,y+2*π) = g (x,y))
    (a : HarmonicSide (core o.R o.z)ᶜ)
    (fl : SmoothBoundary.flux o a.Y = SmoothBoundary.along o.ω (o.fluxWeight*g))
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] (R : T →ₗ[ℝ] ℝ)
    (pair : ∀ z : Frame K, ∃ t,
      μ/4 * Newtonian.mass * ⟪a.Y z.centre,cross z.u z.v⟫ = R t) :
    ∃ (B : Space → Space) (t : T),
      (∀ q, torusForm B o.R o.z q =
        fderiv ℝ (fun z => fderiv ℝ (o.fluxWeight*g) z (o.ω,1)) q) ∧
      o.pressureResponse g B = R t := by
  let w := o.fluxWeight*g
  let q := SmoothBoundary.along o.ω w
  have cg' := cg
  obtain ⟨φ,_,_,pull⟩ := o.response_potential cg' ga gu
  by_cases non : ∃ t, R t ≠ 0
  · obtain ⟨t,ht⟩ := non
    exact ⟨_,(o.pressureResponse g (gradient φ) / R t) • t,pull,by
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ht]⟩
  push Not at non
  have ck : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have cov := closure_minimal cover ck.isClosed
  have vac := a.vacuum isClosed_closure.isOpen_compl (compl_subset_compl.mpr subset_closure)
  have kill (z : Frame K) : ⟪a.Y z.centre,cross z.u z.v⟫ = 0 := by
    obtain ⟨t,ht⟩ := pair z
    exact (mul_eq_zero.mp (ht.trans (non t))).resolve_left
      (mul_ne_zero (div_ne_zero hp.ne' (by norm_num)) Newtonian.mass_pos.ne')
  obtain ⟨O,op,ne,sub,span⟩ := full_patch ck small (Function.surjective_id (α := Frame K))
  have yz : EqOn a.Y (fun _ => 0) O := by
    intro y hy
    exact span y hy _ fun z h => by rw [← h]; exact kill z
  have surf := o.exterior_unique oo vac a.cy.continuous op ne
    (sub.trans (compl_subset_compl.mpr cov)) yz
  have zero : q = 0 := by
    change SmoothBoundary.along o.ω (o.fluxWeight*g) = 0
    rw [← fl]
    funext x
    simp [SmoothBoundary.flux,surf]
  refine ⟨_,0,pull,(o.response_test g q _ pull).symm.trans ?_⟩
  rw [zero]
  simp

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow

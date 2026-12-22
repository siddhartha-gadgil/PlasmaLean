/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingNeumannPressure
public import PlasmaLean.Design.CircularStackPoleCorrection

/-! # Classical Neumann tests only for differentiated kernel weights -/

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

theorem kernel_test (o : CurvedFace) (oo : o.Outward (core o.R o.z))
    (cover : core o.R o.z ⊆ K) (small : ∀ x ∈ K, Metric.infDist x mirrorAxis < 1)
    (hp : 0 < μ) {g : Label} (cg : ContDiff ℝ 3 g)
    (ga : ∀ x y, g (x+2*π,y) = g (x,y)) (gu : ∀ x y, g (x,y+2*π) = g (x,y))
    (solve : NeumannSolvable o)
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] (R : T →ₗ[ℝ] ℝ)
    (c : ∀ z : Frame K, Correction o μ z.centre z.u z.v)
    (pair : ∀ z : Frame K, ∃ t,
      o.pressureResponse g (dipole μ z.centre z.u z.v + (c z).b.Y) = R t) :
    ∃ (B : Space → Space) (t : T),
      (∀ q, torusForm B o.R o.z q =
        fderiv ℝ (fun z => fderiv ℝ (o.fluxWeight*g) z (o.ω,1)) q) ∧
      o.pressureResponse g B = R t := by
  let w := o.fluxWeight*g
  let q := SmoothBoundary.along o.ω w
  have cg' : ContDiff ℝ 2 g := cg.of_le (by norm_num)
  obtain ⟨φ,_,_,pull⟩ := o.response_potential cg' ga gu
  by_cases non : ∃ t, R t ≠ 0
  · obtain ⟨t,ht⟩ := non
    exact ⟨_,(o.pressureResponse g (gradient φ) / R t) • t,pull,by
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ht]⟩
  push Not at non
  have ck : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have cov := closure_minimal cover ck.isClosed
  have cp := ck.of_isClosed_subset isClosed_closure cov
  have ne : (core o.R o.z).Nonempty := by
    obtain ⟨r,pr,go⟩ := oo
    exact ⟨_,(go _ ⟨half_pos pr,half_lt_self pr⟩ 0).1⟩
  have axis : circle 0 ∈ core o.R o.z :=
    mem_pathComponentIn_self (pathComponentIn_nonempty_iff.mp ne)
  obtain ⟨cw,wa,wu⟩ := o.weighted cg' ga gu
  have one : ContDiff ℝ 1 w := cw.of_le (by norm_num)
  have three : ContDiff ℝ 3 w := o.fluxWeight_smooth.mul cg
  have cq : ContDiff ℝ 2 q := (three.fderiv_right (by norm_num)).clm_apply contDiff_const
  have pw : SmoothBoundary.Periodic w := ⟨wa,wu⟩
  obtain ⟨a,ma,fl⟩ := solve q cq (pw.along_per cw o.ω)
  have vac := a.vacuum isClosed_closure.isOpen_compl (compl_subset_compl.mpr subset_closure)
  have rep := Newtonian.represents o oo axis cp a ma
  have kill (z : Frame K) : ⟪a.Y z.centre,cross z.u z.v⟫ = 0 := by
    obtain ⟨t,ht⟩ := pair z
    have ann : SmoothBoundary.cell (w * SmoothBoundary.along o.ω (c z).potential) = 0 :=
      (o.response_test g _ _ (c z).pull).trans (ht.trans (non t))
    rw [SmoothBoundary.parts one pw (c z).regular.1 (c z).regular.2 o.ω,neg_eq_zero] at ann
    have ev := (c z).evaluate oo axis cp a ma rep (fun m => z.outside (cov m))
    rw [fl] at ev
    exact (mul_eq_zero.mp (ev.symm.trans ann)).resolve_left
      (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hp.ne') (by norm_num)) Newtonian.mass_pos.ne')
  obtain ⟨O,op,ne,sub,span⟩ := full_patch ck small (Function.surjective_id (α := Frame K))
  have yz : EqOn a.Y (fun _ => 0) O := by
    intro y hy
    exact span y hy _ fun z h => by rw [← h]; exact kill z
  have surf := o.exterior_unique oo vac a.cy.continuous op ne
    (sub.trans (compl_subset_compl.mpr cov)) yz
  have zero : q = 0 := by
    rw [← fl]
    funext x
    simp [SmoothBoundary.flux,surf]
  refine ⟨_,0,pull,(o.response_test g q _ pull).symm.trans ?_⟩
  rw [zero]
  simp

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow

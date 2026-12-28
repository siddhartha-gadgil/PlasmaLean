/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarMeridian
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLaunchReference

/-! # Physical coordinates for the planar current near a material face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Vacuum Forms Stress CoilControl CoilControl.SmoothBoundary
open PhaseData CurvedFace Fields.QSRank Design.RationalStellarator
variable {Ψ : Space ≃ₜ Space} {j : CurvedFace} {A B : ℝ → ℝ → ℝ}
    {F : Space → Space} {τ b c : ℝ}

open Column.Sheet

private theorem vector_identity (a b c : Space) :
    cross a (cross b c) = ⟪a,c⟫ • b - ⟪a,b⟫ • c := by
  ext k
  fin_cases k <;> simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three] <;> ring

private theorem scalar_identity (a b u v : Space) :
    ⟪cross a b,cross u v⟫ = ⟪a,u⟫*⟪b,v⟫ - ⟪a,v⟫*⟪b,u⟫ := by
  simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

private theorem reversed (u v : Space) : cross u v = -cross v u := by
  ext k
  fin_cases k <;> simp [cross,crossProduct] <;> ring

private theorem rotation {u v n : Space}
    (hv : ‖v‖ = 1) (hn : ‖n‖ = 1)
    (hvu : ⟪v,u⟫ = 0) (huv : cross u v = n) (hnu : cross n u = v) :
    ∃ c : Coordinates, c.origin = 0 ∧
      ∀ x, c.O x = !₂[⟪x,u⟫,⟪x,v⟫,⟪x,n⟫] := by
  have hvn : cross v n = u := by
    rw [← huv,vector_identity,real_inner_self_eq_norm_sq,hv,hvu,one_pow,
      one_smul,zero_smul,sub_zero]
  have expand (x : Space) : x = ⟪x,u⟫ • u + ⟪x,v⟫ • v + ⟪x,n⟫ • n := by
    have m : cross n (cross x n) = x - ⟪x,n⟫ • n := by
      rw [vector_identity,real_inner_self_eq_norm_sq,hn,one_pow,one_smul,real_inner_comm]
    have g : cross x n = ⟪x,v⟫ • u - ⟪x,u⟫ • v := by
      rw [← huv,vector_identity]
    rw [g,← crossBilinear_apply,map_sub,map_smul,map_smul,crossBilinear_apply,
      crossBilinear_apply,hnu,reversed n v,hvn,smul_neg,sub_neg_eq_add,add_comm] at m
    exact (sub_eq_iff_eq_add.mp m.symm)
  let s : Space →ₗᵢ[ℝ] Space :=
    { toFun := fun x => !₂[⟪x,u⟫,⟪x,v⟫,⟪x,n⟫]
      map_add' := by
        intro x y
        ext k
        fin_cases k <;> simp [inner_add_left]
      map_smul' := by
        intro a x
        ext k
        fin_cases k <;> simp [real_inner_smul_left]
      norm_map' := by
        intro x
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [EuclideanSpace.real_norm_sq_eq,← real_inner_self_eq_norm_sq x]
        conv_rhs => rhs; rw [expand x]
        simp [Fin.sum_univ_three,inner_add_right,real_inner_smul_right,sq] }
  refine ⟨⟨s.toLinearIsometryEquiv rfl,0,?_⟩,rfl,fun _ => rfl⟩
  intro a b
  have g₀ : ⟪cross a b,u⟫ = ⟪a,v⟫*⟪b,n⟫ - ⟪a,n⟫*⟪b,v⟫ := by
    rw [← hvn,scalar_identity]
  have g₁ : ⟪cross a b,v⟫ = ⟪a,n⟫*⟪b,u⟫ - ⟪a,u⟫*⟪b,n⟫ := by
    rw [← hnu,scalar_identity]
  have g₂ : ⟪cross a b,n⟫ = ⟪a,u⟫*⟪b,v⟫ - ⟪a,v⟫*⟪b,u⟫ := by
    rw [← huv,scalar_identity]
  change !₂[⟪cross a b,u⟫,⟪cross a b,v⟫,⟪cross a b,n⟫] =
    cross !₂[⟪a,u⟫,⟪a,v⟫,⟪a,n⟫] !₂[⟪b,u⟫,⟪b,v⟫,⟪b,n⟫]
  rw [g₀,g₁,g₂]
  ext k
  fin_cases k <;> simp [cross,crossProduct]

/-- The physical frame is a proper rotation in the sheet coordinates
used for comparison with the three-dimensional kinetic evolution. -/
theorem coordinates (r : RegularMove Ψ) (j : CurvedFace) (e : EmbeddedTorus A B)
    (m : movedPoint Ψ j = torusMap A B) (q : AnglePoint) :
    ∃ c : Coordinates, c.origin = 0 ∧
      (∀ z, c.axial z = -⟪movedNormal Ψ j q,0+z⟫) ∧
      (∀ F, c.O (F (movedPoint Ψ j q)) = components Ψ j F q) ∧
      ∀ x, c.O x 1 = ⟪x,secondAxis Ψ j q⟫ := by
  obtain ⟨_,b,d,_,_,g,o⟩ := frame r j e m q
  obtain ⟨c,co,eq⟩ := rotation b d g o rfl
  refine ⟨c,co,fun z => ?_,fun F => eq _,fun x => ?_⟩
  · rw [Coordinates.axial,co,sub_zero,eq,zero_add]
    change ⟪z,-movedNormal Ψ j q⟫ = _
    rw [inner_neg_right,real_inner_comm]
  · rw [eq]
    rfl

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

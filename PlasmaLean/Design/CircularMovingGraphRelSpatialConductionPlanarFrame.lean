/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarMatching

/-! # Poloidal coarea and a right-handed local frame -/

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

/-- Left-to-right unit normal for a core-to-exterior traversal. -/
def outward (Ψ : Space ≃ₜ Space) (i : CurvedFace) (q : AnglePoint) :=
  -movedNormal Ψ i q

/-- Unnormalised tangent. Its sign is chosen intrinsically from the
outward normal and the increasing cylindrical longitude. -/
def poloidal (Ψ : Space ≃ₜ Space) (i : CurvedFace) (q : AnglePoint) :=
  movedArea Ψ i q • cross (longitudeField (movedPoint Ψ i q)) (outward Ψ i q)

def firstAxis (Ψ : Space ≃ₜ Space) (i : CurvedFace) (q : AnglePoint) :=
  ‖poloidal Ψ i q‖⁻¹ • poloidal Ψ i q

def secondAxis (Ψ : Space ≃ₜ Space) (i : CurvedFace) (q : AnglePoint) :=
  cross (outward Ψ i q) (firstAxis Ψ i q)

private theorem triple_cross (a b c : Space) :
    cross a (cross b c) = ⟪a,c⟫ • b - ⟪a,b⟫ • c := by
  ext k
  fin_cases k <;> simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three] <;> ring

theorem poloidal_eq (e : EmbeddedTorus R z) (m : movedPoint Ψ i = torusMap R z)
    (o : Oriented Ψ i (torusMap R z) σ) (q : AnglePoint) :
    poloidal Ψ i q = (-σ) • fderiv ℝ (torusMap R z) q (1,0) := by
  let J := fderiv ℝ (torusMap R z) q
  have a : movedArea Ψ i q • outward Ψ i q = (-σ) • cross (J (1,0)) (J (0,1)) := by
    unfold J outward
    rw [o.2,smul_smul,← mul_assoc,neg_mul,o.sq,neg_mul,one_mul,neg_smul,smul_neg]
  have pull (v) : ⟪longitudeField (torusMap R z q),J v⟫ = v.2 :=
    DFunLike.congr_fun (longitude e q) v
  rw [poloidal,m,← crossBilinear_apply,← map_smul,a,map_smul,crossBilinear_apply,
    triple_cross,pull,pull,one_smul,zero_smul,sub_zero]

theorem speed_eq (e : EmbeddedTorus R z) (m : movedPoint Ψ i = torusMap R z)
    (o : Oriented Ψ i (torusMap R z) σ) (q : AnglePoint) :
    ‖poloidal Ψ i q‖ = ‖fderiv ℝ (torusMap R z) q (1,0)‖ := by
  rw [poloidal_eq e m o,norm_smul,Real.norm_eq_abs,abs_neg,o.1,one_mul]

theorem speed_pos (r : RegularMove Ψ) (i : CurvedFace) (e : EmbeddedTorus R z)
    (m : movedPoint Ψ i = torusMap R z) (q : AnglePoint) : 0 < ‖poloidal Ψ i q‖ := by
  obtain ⟨σ,o⟩ := oriented r i m
  rw [speed_eq e m o,norm_pos_iff]
  intro h
  have z := e.immersion q (h.trans (map_zero _).symm)
  simp at z

private theorem perp (a b : Space) :
    ⟪cross a b,a⟫ = 0 ∧ ⟪cross a b,b⟫ = 0 := by
  constructor <;> simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three] <;> ring

private theorem gram_sq (a b : Space) :
    ‖cross a b‖^2 = ‖a‖^2 * ‖b‖^2 - ⟪b,a⟫^2 := by
  simp only [← real_inner_self_eq_norm_sq]
  simp [EuclideanSpace.real_norm_sq_eq,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

/-- The three vectors in increasing component order form a right-handed
orthonormal frame whose third coordinate points out of the body. -/
theorem frame (r : RegularMove Ψ) (i : CurvedFace) (e : EmbeddedTorus R z)
    (m : movedPoint Ψ i = torusMap R z) (q : AnglePoint) :
    let u := firstAxis Ψ i q
    let v := secondAxis Ψ i q
    let n := outward Ψ i q
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖n‖ = 1 ∧ ⟪u,n⟫ = 0 ∧ ⟪v,n⟫ = 0 ∧ ⟪v,u⟫ = 0 ∧
      cross u v = n := by
  have a : ‖firstAxis Ψ i q‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ)
    (norm_pos_iff.mp (speed_pos r i e m q))
  have b : ‖outward Ψ i q‖ = 1 := by rw [outward,norm_neg,r.normal_unit]
  have c : ⟪firstAxis Ψ i q,outward Ψ i q⟫ = 0 := by
    rw [firstAxis,poloidal,real_inner_smul_left,real_inner_smul_left,(perp _ _).2,mul_zero,mul_zero]
  refine ⟨a,?_,b,c,(perp _ _).1,(perp _ _).2,?_⟩
  · change ‖cross (outward Ψ i q) (firstAxis Ψ i q)‖ = 1
    have h := gram_sq (outward Ψ i q) (firstAxis Ψ i q)
    rw [b,a,c] at h
    nlinarith [norm_nonneg (cross (outward Ψ i q) (firstAxis Ψ i q))]
  · change cross (firstAxis Ψ i q) (cross (outward Ψ i q) (firstAxis Ψ i q)) = _
    rw [triple_cross,real_inner_self_eq_norm_sq,a,c,one_pow,one_smul,zero_smul,sub_zero]

private theorem cycle (a b c : Space) : ⟪a,cross b c⟫ = ⟪cross a b,c⟫ := by
  simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

/-- Jacobian for testing an arbitrary tangent current against dφ.
After surface integration the longitudinal component is weighted by
the speed of the poloidal curve. -/
theorem longitude_pair (r : RegularMove Ψ) (i : CurvedFace) (e : EmbeddedTorus R z)
    (m : movedPoint Ψ i = torusMap R z) (q : AnglePoint) (a b : ℝ) :
    movedArea Ψ i q * ⟪longitudeField (movedPoint Ψ i q),
      a • firstAxis Ψ i q + b • secondAxis Ψ i q⟫ = ‖poloidal Ψ i q‖ * b := by
  have z : ⟪longitudeField (movedPoint Ψ i q),firstAxis Ψ i q⟫ = 0 := by
    rw [real_inner_comm,firstAxis,poloidal,real_inner_smul_left,real_inner_smul_left,
      (perp _ _).1,mul_zero,mul_zero]
  have h : movedArea Ψ i q * ⟪longitudeField (movedPoint Ψ i q),secondAxis Ψ i q⟫ =
      ‖poloidal Ψ i q‖ := by
    rw [secondAxis,cycle,← real_inner_smul_left,← poloidal,firstAxis,
      real_inner_smul_right,real_inner_self_eq_norm_sq,pow_two,
      inv_mul_cancel_left₀ (speed_pos r i e m q).ne']
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,z,mul_zero,zero_add,
    mul_left_comm,h,mul_comm]

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

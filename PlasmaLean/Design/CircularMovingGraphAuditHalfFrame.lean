/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditHalfTests

/-! # A common control on the two tangent fields and the inverse frame -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.HalfAudit
open WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {f w r s : Label} {U V : Plane → Plane} {E M : ℝ}

/-- The norm on the real two-dimensional label plane is the max norm.
The last inequality bounds the inverse, without differentiating it. -/
structure BoundedFrame (U V : Plane → Plane) (B : ℝ) : Prop where
  cu : ContDiff ℝ 1 U
  cv : ContDiff ℝ 1 V
  per : ∀ t : Plane, t = (2*π,0) ∨ t = (0,2*π) →
    ∀ q, U (q+t) = U q ∧ V (q+t) = V q
  u : ∀ q, ‖U q‖ ≤ B ∧ ‖fderiv ℝ U q‖ ≤ B
  v : ∀ q, ‖V q‖ ≤ B ∧ ‖fderiv ℝ V q‖ ≤ B
  inv : ∀ (q : Plane) (a b : ℝ), max ‖a‖ ‖b‖ ≤ B * ‖a • U q + b • V q‖

variable {B : ℝ}

namespace BoundedFrame

theorem nonneg (h : BoundedFrame U V B) : 0 ≤ B :=
  (norm_nonneg _).trans (h.u 0).1

theorem det (h : BoundedFrame U V B) (q : Plane) :
    InvariantGraph.area (U q) (V q) ≠ 0 := by
  apply frame_det
  · intro t eq
    have e := le_trans (le_max_right _ _) (h.inv q (-t) 1)
    norm_num [eq] at e
  · intro eq
    have e := le_trans (le_max_left _ _) (h.inv q 1 0)
    norm_num [eq] at e

theorem inverse (h : BoundedFrame U V B) (d : Plane) :
    ∃ r s : Label, ContDiff ℝ 1 r ∧ Periodic r ∧ ContDiff ℝ 1 s ∧ Periodic s ∧
      ∀ q, r q • U q + s q • V q = d := by
  have per (F : Plane → Plane → ℝ) : Periodic (fun q => F (U q) (V q)) := by
    constructor
    · intro x y
      have e := h.per _ (Or.inl rfl) (x,y)
      simpa using congrArg₂ F e.1 e.2
    · intro x y
      have e := h.per _ (Or.inr rfl) (x,y)
      simpa using congrArg₂ F e.1 e.2
  have cd : ContDiff ℝ 1 (fun q => InvariantGraph.area (U q) (V q)) :=
    (h.cu.fst.mul h.cv.snd).sub (h.cu.snd.mul h.cv.fst)
  have ca : ContDiff ℝ 1 (fun q => InvariantGraph.area d (V q)) :=
    (contDiff_const.mul h.cv.snd).sub (contDiff_const.mul h.cv.fst)
  have cb : ContDiff ℝ 1 (fun q => InvariantGraph.area (U q) d) :=
    (h.cu.fst.mul contDiff_const).sub (h.cu.snd.mul contDiff_const)
  refine ⟨_,_,ca.div cd h.det,per (fun u v => InvariantGraph.area d v / InvariantGraph.area u v),
    cb.div cd h.det,per (fun u v => InvariantGraph.area u d / InvariantGraph.area u v),?_⟩
  intro q
  have e : InvariantGraph.area d (V q) • U q + InvariantGraph.area (U q) d • V q =
      InvariantGraph.area (U q) (V q) • d := by
    ext <;> simp [InvariantGraph.area] <;> ring
  simp only [Pi.div_apply]
  rw [div_eq_inv_mul,div_eq_inv_mul,mul_smul,mul_smul,← smul_add,e,inv_smul_smul₀ (h.det q)]

end BoundedFrame

end Persist.GraphMetric.HalfAudit
end PlasmaLean.Circular.Construction.Flow

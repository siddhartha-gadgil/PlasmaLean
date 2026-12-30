/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2SmallTrace

/-! # Independence on both sides of a reference interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {X Y Z : Space → Space}
    {A B : Map3} {δ ε l m : ℝ} {Ψ : Space ≃ₜ Space} {W : Set Space}

theorem representative (i : CurvedFace) (z : Plane) :
    ∃ q ∈ angularCell, i.toTestFace.map q = i.toTestFace.map z := by
  have p : 0 < 2*π := by positivity
  obtain ⟨m,hm,_⟩ := existsUnique_add_zsmul_mem_Ico p z.1 0
  obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ico p z.2 0
  refine ⟨_,?_,periodic_add_int (period i _ (Or.inl rfl)) (period i _ (Or.inr rfl)) z m n⟩
  simp only [zero_add,zsmul_eq_mul,mul_comm (m : ℝ),mul_comm (n : ℝ)] at hm hn
  exact ⟨Ico_subset_Icc_self hm,Ico_subset_Icc_self hn⟩

private theorem combinations {u v : Plane} (nz : InvariantGraph.area u v ≠ 0)
    (a : Plane) (h : a.1 • u + a.2 • v = 0) : a = 0 := by
  have x : a.1 * u.1 + a.2 * v.1 = 0 := congrArg Prod.fst h
  have y : a.1 * u.2 + a.2 * v.2 = 0 := congrArg Prod.snd h
  unfold InvariantGraph.area at nz
  ext
  · apply (mul_eq_zero.mp _).resolve_right nz
    change a.1 * (u.1 * v.2 - u.2 * v.1) = 0
    linear_combination v.2 * x - v.1 * y
  · apply (mul_eq_zero.mp _).resolve_right nz
    change a.2 * (u.1 * v.2 - u.2 * v.1) = 0
    linear_combination u.1 * y - u.2 * x

theorem independent (i : CurvedFace) (p : 0 < l) (q a : Plane)
    (h : a.1 • (l • i.X (i.toTestFace.map q)) + a.2 • (l • i.Y (i.toTestFace.map q)) = 0) :
    a = 0 := by
  have nz : InvariantGraph.area (i.U q) (i.V q) ≠ 0 :=
    i.frame.choose_spec.choose_spec.2.2.2.2.1 q
  apply combinations nz
  apply (show Function.Injective (fderiv ℝ i.toTestFace.map q) from i.emb.immersion q)
  rw [map_add,map_smul,map_smul,i.components.1,i.components.2,map_zero]
  rw [smul_comm a.1,smul_comm a.2,← smul_add,smul_eq_zero,or_iff_right p.ne'] at h
  exact h

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow

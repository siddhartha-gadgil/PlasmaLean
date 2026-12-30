/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSmooth

/-! # A common phase cylinder for the four angular sectors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {f g : Space → ℝ} {k : Mode} {θ : ℝ} {p : Space}

variable {a : Preparation} {c q R C K : ℝ} {Ω : Set Space}
  {x : Zone a c 1} {D : Data}
  (l : SpatialLaunch x q R C K Ω D)


theorem piece_sign (x : Zone a c 1) (q : ℝ) (D : Data) (k : Mode)
    (i : Fin 6) (z p : Space) :
    piece x q D k i z (-p) = parity k * piece x q D k i z p :=
  (piece_pure x q D k i z).even_odd p

include l

theorem piece_ball : ∃ A > (0:ℝ), ∀ (k : Mode) (i : Fin 6) (z p : Space),
    piece x q D k i z p ≠ 0 → ‖z‖ ≤ A ∧ ‖p‖ ≤ R := by
  have h := (l.compact.isCompact.image continuous_fst).isBounded
  obtain ⟨r,j⟩ := h.subset_closedBall (0:Space)
  refine ⟨max 1 r,lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro k i z p e
  by_contra f
  apply e
  apply part_zero
  intro y m
  by_contra a
  have b := l.support (z,i,y) a
  have s : z ∈ closedBall (0:Space) r := j ⟨(z,i,y),subset_tsupport _ a,rfl⟩
  exact f ⟨(mem_closedBall_zero_iff.mp s).trans (le_max_right ..),m.ge.trans b.2⟩

theorem piece_compact (k : Mode) (i : Fin 6) :
    HasCompactSupport (fun y : Space × Space => piece x q D k i y.1 y.2) := by
  obtain ⟨A,_,s⟩ := piece_ball l
  exact HasCompactSupport.intro
    ((isCompact_closedBall (0:Space) A).prod (isCompact_closedBall (0:Space) R)) <|
    fun y h => not_ne_iff.mp fun e => h ⟨mem_closedBall_zero_iff.mpr (s k i y.1 y.2 e).1,
      mem_closedBall_zero_iff.mpr (s k i y.1 y.2 e).2⟩

theorem piece_lipschitz (k : Mode) (i : Fin 6) :
    ∃ B : ℝ≥0, LipschitzWith B (fun y : Space × Space => piece x q D k i y.1 y.2) := by
  let f (y : Space × Space) := piece x q D k i y.1 y.2
  have c : ContDiff ℝ ∞ f := piece_smooth l k i
  have a : HasCompactSupport (fderiv ℝ f) := (piece_compact l k i).fderiv ℝ
  obtain ⟨B,h⟩ := a.isCompact.exists_bound_of_continuousOn
    (c.continuous_fderiv (by simp)).continuousOn
  refine ⟨B.toNNReal,lipschitzWith_of_nnNorm_fderiv_le (c.differentiable (by simp)) ?_⟩
  intro z
  by_cases m : z ∈ tsupport (fderiv ℝ f)
  · exact (show ‖fderiv ℝ f z‖ ≤ (B.toNNReal:ℝ) from (h z m).trans (Real.le_coe_toNNReal _))
  rw [image_eq_zero_of_notMem_tsupport m,nnNorm_zero]
  exact bot_le

theorem piece_linear : ∃ B > (0:ℝ), ∀ k : Mode, k ≠ .scalar →
    ∀ (i : Fin 6) (z p : Space), |piece x q D k i z p| ≤ B * ‖p‖ := by
  choose C h using piece_lipschitz l
  obtain ⟨B,b⟩ := (Set.finite_range (fun j : Mode × Fin 6 => (C j.1 j.2:ℝ))).bddAbove
  refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro k n i z p
  have a := (h k i).dist_le_mul (z,p) (z,0)
  have d : piece x q D k i z 0 = 0 := part_at_zero _ n
  simp only [d,Prod.dist_eq,dist_self,dist_zero_right,
    max_eq_right (norm_nonneg _)] at a
  exact a.trans (mul_le_mul_of_nonneg_right
    ((show (C k i:ℝ) ≤ B from b ⟨(k,i),rfl⟩).trans (le_max_right ..)) (norm_nonneg _))

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

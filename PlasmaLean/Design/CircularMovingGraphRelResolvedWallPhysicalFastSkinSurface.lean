/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSkinSquare

/-! # Linear volume bounds for compact continuously differentiable surfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Forms Contract Design.RationalStellarator PolynomialField Vacuum Fields.QSRank
namespace WallPhysical.Fast.Skin
variable {τ β : ℝ}


variable {K : ℝ≥0} {F : ℝ × ℝ → Space} {a : ℝ} {U : Set Space} {p : ℝ × ℝ}

theorem disk (r : 0 < a) (lip : LipschitzOnWith K F (closedBall p a)) :
    Linear (F '' closedBall p a) := by
  let b := p - (a,a)
  let V := Icc (0:ℝ) (2*a) ×ˢ Icc (0:ℝ) (2*a)
  have eq : (fun x => x + b) '' V = closedBall p a := by
    ext x
    rw [mem_closedBall,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le]
    constructor
    · rintro ⟨z,⟨⟨l,u⟩,⟨s,t⟩⟩,rfl⟩
      simp only [b,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
      constructor <;> constructor <;> linarith
    rintro ⟨⟨l,u⟩,⟨s,t⟩⟩
    refine ⟨x-b,?_,sub_add_cancel ..⟩
    simp only [V,mem_prod,mem_Icc,b,Prod.fst_sub,Prod.snd_sub]
    constructor <;> constructor <;> linarith
  have e : LipschitzWith 1 (fun x => x + b) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp [dist_add_right]
  have j : MapsTo (fun x => x + b) V (closedBall p a) :=
    fun x k => eq ▸ mem_image_of_mem _ k
  have g := lip.comp e.lipschitzOnWith j
  rw [← eq,image_image]
  exact square (by positivity) g

/-- Only a local C¹ parametrization covering the surface near each
point is needed. No quantitative lower bound for the Jacobian is used. -/
theorem surface (h : IsCompact U)
    (charts : ∀ x ∈ U, ∃ (F : ℝ × ℝ → Space) (p : ℝ × ℝ), ContDiffAt ℝ 1 F p ∧
      ∀ V ∈ 𝓝 p, F '' V ∈ 𝓝[U] x) :
    Linear U := by
  apply compact h
  intro x e
  obtain ⟨F,p,j,k⟩ := charts x e
  obtain ⟨K,S,n,u⟩ := j.exists_lipschitzOnWith
  obtain ⟨a,r,g⟩ := Metric.mem_nhds_iff.mp n
  have q := half_pos r
  exact ⟨F '' closedBall p (a/2),k _ (closedBall_mem_nhds _ q),
    disk q (u.mono ((closedBall_subset_ball (half_lt_self r)).trans g))⟩

end WallPhysical.Fast.Skin
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

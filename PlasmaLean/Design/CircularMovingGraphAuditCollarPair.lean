/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditNormalLift

/-! # Disjoint collar extensions and exact invariance of each collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open Frequency Forms Contract
open scoped ContDiff
namespace LiftAudit

variable {i o : CurvedFace} {V₁ V₂ : Set Space}
    (a : Extension i V₁) (b : Extension o V₂)

/-- The linear displacement, with the two surfaces supplied independently. -/
def displacement : SurfacePair →ₗ[ℝ] (Space → Space) :=
  a.E.comp (LinearMap.fst _ _ _) + b.E.comp (LinearMap.snd _ _ _)

theorem displacement_eq (x : SurfacePair) (y : Space) :
    displacement a b x y = a.E x.1 y + b.E x.2 y := rfl

theorem supported (x : SurfacePair) (y : Space) (j : y ∉ a.K ∪ b.K) :
    displacement a b x y = 0 := by
  rw [displacement_eq,a.fix _ _ (fun m => j (Or.inl m)),b.fix _ _ (fun m => j (Or.inr m)),
    zero_add]

theorem smooth : ContDiff ℝ 15 (fun p : SurfacePair × Space => displacement a b p.1 p.2) :=
  (a.reg.comp ((contDiff_fst.fst).prodMk contDiff_snd)).add
    (b.reg.comp ((contDiff_fst.snd).prodMk contDiff_snd))

theorem Extension.invariant :
    ∀ᶠ x in 𝓝 (0 : ScalarModes), (fun y => y + a.E x y) '' V₁ = V₁ := by
  filter_upwards [graph_diffeo a.E a.compact a.fix (a.reg.of_le (by norm_num))] with x h
  obtain ⟨Ψ,e,_⟩ := h
  have j (y : Space) (n : y ∉ V₁) : Ψ y = y := by
    rw [e,a.fix _ _ (mt (@a.inside y) n),add_zero]
  rw [← show ⇑Ψ = (fun y => y + a.E x y) from funext e]
  apply Subset.antisymm
  · rintro _ ⟨y,k,rfl⟩
    by_contra h
    exact h ((Ψ.injective (j _ h)).symm ▸ k)
  intro y m
  obtain ⟨z,rfl⟩ := Ψ.surjective y
  exact ⟨z,by_contra fun n => n ((j z n) ▸ m),rfl⟩

theorem same_collars (dis : Disjoint V₁ V₂) :
    ∀ᶠ x in 𝓝 (0 : SurfacePair),
      (fun y => y + displacement a b x y) '' V₁ = V₁ ∧
      (fun y => y + displacement a b x y) '' V₂ = V₂ := by
  have r : Tendsto Prod.fst (𝓝 (0:SurfacePair)) (𝓝 0) := continuousAt_fst
  have t : Tendsto Prod.snd (𝓝 (0:SurfacePair)) (𝓝 0) := continuousAt_snd
  filter_upwards [r.eventually a.invariant,t.eventually b.invariant] with x h k
  constructor
  · refine (Set.image_congr ?_).trans h
    intro y hy
    rw [displacement_eq,b.fix _ _ (fun z => disjoint_left.mp dis hy (b.inside z)),add_zero]
  refine (Set.image_congr ?_).trans k
  intro y hy
  rw [displacement_eq,a.fix _ _ (fun z => disjoint_left.mp dis (a.inside z) hy),zero_add]

end LiftAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingVariationalEquilibrium

/-! # Finite-rank approximation of compact operators into inner product spaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Metric

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Project the image onto the span of a finite net for the closed unit ball's
image. Only this finite-dimensional subspace needs to be complete. -/
theorem hilbert_approx {F : X →L[ℝ] Y} (compact : IsCompactOperator F) :
    F ∈ closure {G : X →L[ℝ] Y | FiniteDimensional ℝ G.range} := by
  rw [Metric.mem_closure_iff]
  intro ε pe
  obtain ⟨K,ck,inc⟩ := compact.image_closedBall_subset_compact 1
  obtain ⟨s,_,fs,cover⟩ := finite_cover_balls_of_compact ck (half_pos pe)
  let P := Submodule.span ℝ s
  have : FiniteDimensional ℝ P := Module.Finite.span_of_finite ℝ fs
  let G := P.starProjection.comp F
  have sub : G.range ≤ P := by
    rintro _ ⟨x,rfl⟩
    exact P.starProjection_apply_mem (F x)
  refine ⟨G,Submodule.finiteDimensional_of_le sub,?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm
    (half_pos pe).le ?_) (half_lt_self pe)
  intro x hx
  have fx : F x ∈ K := inc ⟨x,by simp [mem_closedBall,hx],rfl⟩
  obtain ⟨y,hy,m⟩ := mem_iUnion₂.mp (cover fx)
  change ‖F x - P.starProjection (F x)‖ ≤ ε / 2
  rw [← dist_eq_norm,P.dist_starProjection_eq_infDist]
  exact (infDist_le_dist_of_mem (show y ∈ P from Submodule.subset_span hy)).trans
    (mem_ball.mp m).le

end PlasmaLean.Circular.Construction.Flow.Persist

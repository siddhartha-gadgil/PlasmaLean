/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionTraceProjection

/-! # Tangency and normal-velocity compatibility for two parametrizations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

variable {i : CurvedFace} {Ψ : Space ≃ₜ Space} {I : Set ℝ} {t : ℝ}
    {R P : ℝ → Space ≃ₜ Space}

/-- Two velocities agreeing normally with a third agree normally with each other. -/
theorem Joined.sub {E : Plane → Space} {Φ : Space ≃ₜ Space} {X Z L : Space → Space}
    (a : Joined E Φ X L) (b : Joined E Φ Z L) : Joined E Φ X Z := by
  intro q
  obtain ⟨x,h⟩ := a q
  obtain ⟨z,k⟩ := b q
  exact ⟨x-z,by rw [map_sub,h,k,sub_sub_sub_cancel_right]⟩

namespace Faces

/-- A curve in an interface has tangent derivative, including at a
one-sided time endpoint. No choice of a continuous global angle is needed. -/
theorem tangent (r : RegularMove Ψ) (a : i.Outward (core i.R i.z))
    (ht : t ∈ I) (d : UniqueDiffWithinAt ℝ I t) {y : ℝ → Space} {w : Space}
    (h : HasDerivWithinAt y w I t) (k : MapsTo y I (range (movedPoint Ψ i)))
    {q : Plane} (e : y t = movedPoint Ψ i q) :
    ∃ z : Plane, fderiv ℝ (movedPoint Ψ i) q z = w := by
  obtain ⟨L,l,b,p⟩ := moved_projection r a q
  have n : DifferentiableAt ℝ L (y t) := by rwa [e]
  have v := n.hasFDerivAt.comp_hasDerivWithinAt t h
  have u : HasFDerivAt (movedPoint Ψ i) (fderiv ℝ (movedPoint Ψ i) q) ((L ∘ y) t) := by
    rw [Function.comp_apply,e,b]
    exact ((r.point_smooth i).differentiable (by norm_num) q).hasFDerivAt
  have z := u.comp_hasDerivWithinAt t v
  have c : Tendsto y (𝓝[I] t) (𝓝 (movedPoint Ψ i q)) := by
    rw [← e]
    exact h.continuousWithinAt
  have m : y =ᶠ[𝓝[I] t] movedPoint Ψ i ∘ (L ∘ y) := by
    filter_upwards [self_mem_nhdsWithin,c.eventually p] with s hs b'
    exact (b' (k hs)).symm
  exact ⟨_,((z.congr_of_eventuallyEq_of_mem m ht).derivWithin d).symm.trans
    (h.derivWithin d)⟩

/-- Two regular motions taking the same interface to the same set
agree normally, regardless of their tangential reparametrization. -/
theorem joined (r : RegularMove Ψ) (a : i.Outward (core i.R i.z))
    (ht : t ∈ I) (d : UniqueDiffWithinAt ℝ I t) (c : Regular R) (p : Regular P)
    (j : ∀ x ∈ range (movedPoint Ψ i), 0 < J R t x)
    (e : ∀ s ∈ I, P s '' range (movedPoint Ψ i) = R s '' range (movedPoint Ψ i)) :
    Joined (movedPoint Ψ i) (R t) (spatialVelocity P t) (spatialVelocity R t) := by
  intro q
  have m : R t (movedPoint Ψ i q) ∈ P t '' range (movedPoint Ψ i) := by
    rw [e t ht]
    exact mem_image_of_mem _ (mem_range_self q)
  obtain ⟨x,hx,b⟩ := m
  have l : Relative.label R P x t = movedPoint Ψ i q := by
    rw [Relative.label,b,(R t).symm_apply_apply]
  have k : MapsTo (Relative.label R P x) I (range (movedPoint Ψ i)) := by
    intro s hs
    have g : P s x ∈ R s '' range (movedPoint Ψ i) := by
      rw [← e s hs]
      exact mem_image_of_mem _ hx
    rw [(R s).image_eq_preimage_symm] at g
    exact g
  have u := j _ (k ht)
  obtain ⟨z,f⟩ := tangent r a ht d (Relative.regular c p u).hasDerivAt.hasDerivWithinAt k l
  have ct : ContDiff ℝ 2 (R t) := c.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨z,?_⟩
  rw [fderiv_comp _ (ct.differentiable (by norm_num) _)
    ((r.point_smooth i).differentiable (by norm_num) _),ContinuousLinearMap.comp_apply,f]
  have h := Relative.rate c p u
  rw [l,b] at h
  exact h

end Faces

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

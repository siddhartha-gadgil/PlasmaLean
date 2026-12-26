/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphExteriorLimit
public import PlasmaLean.Design.CircularMovingGraphPotential
public import PlasmaLean.Design.CircularMovingGraphClassical
public import PlasmaLean.Design.CircularMovingGraphPrimitiveGlue

/-! # Harmonic sides reconstructed from regular weak fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth




open Metric

variable {D U : Set Space} {W : Space → Space} {v : gradientSpace U}
  {n : ℕ} {work : (Space → Space) → ℝ}

private theorem normalize_side (mu : MeasurableSet U) (reg : RegularField n U work v)
    (cw : ContDiff ℝ 1 W) (eq : v.val =ᵐ[volume.restrict U] W)
    (hd : closure (interior U) = D)
    (far : IsCompact D ∨ ∃ R : ℝ, 0 < R ∧ {x : Space | R < ‖x‖} ⊆ U)
    {f : Space → ℝ} (cf : ContDiff ℝ 1 f) (df : ∀ x ∈ D, HasFDerivAt f (innerSL ℝ (W x)) x) :
    ∃ g : Space → ℝ, ContDiff ℝ 1 g ∧ Tendsto g (cocompact Space) (𝓝 0) ∧
      ∀ x ∈ D, HasFDerivAt g (innerSL ℝ (W x)) x := by
  rcases far with cp | ⟨R,pR,sub⟩
  · obtain ⟨r,pr,hr⟩ := cp.isBounded.subset_ball_lt 0 0
    let b : ContDiffBump (0 : Space) := ⟨r,r+1,pr,lt_add_one r⟩
    have cb : ContDiff ℝ 1 (⇑b) := b.contDiff (n := 1)
    refine ⟨fun x => b x * f x,cb.mul cf,?_,?_⟩
    · apply tendsto_const_nhds.congr'
      filter_upwards [b.hasCompactSupport.isCompact.compl_mem_cocompact] with x hx
      rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
    · intro x hx
      apply (df x hx).congr_of_eventuallyEq
      filter_upwards [isOpen_ball.mem_nhds (hr hx)] with z hz
      rw [b.one_of_mem_closedBall (ball_subset_closedBall hz),one_mul]
  · have s : {x : Space | R < ‖x‖} ⊆ interior U :=
      interior_maximal sub (isOpen_lt continuous_const continuous_norm)
    have inc : {x : Space | R < ‖x‖} ⊆ D := hd ▸ s.trans subset_closure
    obtain ⟨a,lim⟩ := exterior_limit mu v reg.div cw.continuous eq.symm pR sub
      (fun x hx => df x (inc hx))
    exact ⟨fun x => f x - a,cf.sub contDiff_const,by simpa using lim.sub_const a,
      fun x hx => (df x hx).sub_const a⟩

/-- Given local extension germs at the boundary, an exact weak gradient
has a classical harmonic representative on the entire closed side. -/
theorem harmonic_side_exact (mu : MeasurableSet U) (reg : RegularField n U work v)
    (cw : ContDiff ℝ 1 W) (eq : v.val =ᵐ[volume.restrict U] W)
    (hd : closure (interior U) = D)
    (patch : ∀ u : Space → ℝ, (∀ p ∈ interior U, HasFDerivAt u (innerSL ℝ (W p)) p) →
      ∀ x ∈ frontier (interior U), Patch (interior U) u x)
    (far : IsCompact D ∨ ∃ R : ℝ, 0 < R ∧ {x : Space | R < ‖x‖} ⊆ U) :
    ∃ a : HarmonicSide D, a.Y = W := by
  have e : v.val =ᵐ[volume.restrict (interior U)] W :=
    eq.filter_mono (ae_mono (Measure.restrict_mono interior_subset le_rfl))
  obtain ⟨u,du⟩ := gradient_potential isOpen_interior interior_subset cw.continuous.continuousOn e
  obtain ⟨f,cf,_,df⟩ := glue_primitive isOpen_interior du cw.continuous (patch u du)
  have div := rep_div reg.div cw eq
  rw [hd] at df div
  obtain ⟨g,cg,lim,dg⟩ := normalize_side mu reg cw eq hd far cf df
  refine ⟨⟨g,W,cg,cw,lim,?_,fun x hx => div hx⟩,rfl⟩
  intro x hx z
  rw [(dg x hx).fderiv]
  rfl

theorem harmonic_side (mu : MeasurableSet U) (reg : RegularField n U work v)
    (cw : ContDiff ℝ 1 W) (eq : v.val =ᵐ[volume.restrict U] W)
    (hd : closure (interior U) = D)
    (patch : ∀ u : Space → ℝ, (∀ p ∈ interior U, HasFDerivAt u (innerSL ℝ (W p)) p) →
      ∀ x ∈ frontier (interior U), Patch (interior U) u x)
    (far : IsCompact D ∨ ∃ R : ℝ, 0 < R ∧ {x : Space | R < ‖x‖} ⊆ U) :
    ∃ a : HarmonicSide D, v.val =ᵐ[volume.restrict U] a.Y := by
  obtain ⟨a,h⟩ := harmonic_side_exact mu reg cw eq hd patch far
  exact ⟨a,h.symm ▸ eq⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

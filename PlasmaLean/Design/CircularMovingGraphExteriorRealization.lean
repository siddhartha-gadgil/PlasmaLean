/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphGlobalCorrection
public import PlasmaLean.Design.CircularMovingGraphExteriorHarmonic
public import PlasmaLean.Design.CircularMovingGraphStackClassical

/-! # Exterior realization for a fixed incident field -/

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
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

open Metric


variable {Ψ : Space ≃ₜ Space}


theorem exterior_realization (o : CurvedFace) (oo : o.Outward (core o.R o.z))
    (co : IsCompact (closure (core o.R o.z))) (op : IsOpen (core o.R o.z))
    (h : RegularMove Ψ) (cp : IsCompact L)
    (fix : ∀ t y, y ∉ L → D t y = 0) {t : X} (mov : ∀ y, Ψ y = y + D t y)
    {v : gradientSpace (core o.R o.z)ᶜ} (sol : WeakCorrection D (core o.R o.z)ᶜ B t v)
    {S : Set Space} (win : L ⊆ interior S)
    (inc : closure (Ψ '' core o.R o.z) ⊆ interior S) {R : Space → Space}
    (r : PhysicalRegion (Ψ '' (core o.R o.z)ᶜ) S (transported Ψ (B + v.val)) R)
    (cb : ContDiffOn ℝ 1 B (interior S))
    (db : ∀ x ∈ interior (Ψ '' (core o.R o.z)ᶜ) ∩ interior S, fieldDiv B x = 0)
    {ζ : Space → ℝ} (c : ContDiff ℝ 2 ζ) (k : HasCompactSupport ζ)
    (d : ∀ y ∈ Ψ '' (core o.R o.z)ᶜ, HasFDerivAt ζ (innerSL ℝ (transported Ψ B y - B y)) y) :
    ∃ g : HarmonicSide (Ψ '' (core o.R o.z)ᶜ),
      MemLp g.Y 2 (volume.restrict (Ψ '' (core o.R o.z)ᶜ)) ∧
      ∀ y ∈ interior S, B y + g.Y y = R y := by
  have f (x) (m : x ∉ L) : Ψ x = x := by rw [mov,fix t x m,add_zero]
  obtain ⟨w,eq⟩ := h.transport_correction op.measurableSet.compl cp f v c k d
  have cs : IsCompact (closure (Ψ '' core o.R o.z)) := by
    rw [← Ψ.image_closure]
    exact co.image Ψ.continuous
  have sub : (L ∪ closure (Ψ '' core o.R o.z))ᶜ ⊆ (core o.R o.z)ᶜ := by
    intro y m a
    exact m (.inr (subset_closure ⟨y,a,f y (fun l => m (.inl l))⟩))
  obtain ⟨W,cw,ew,dw,near⟩ := global_correction D h cp fix mov sol (cp.union cs)
    subset_union_left sub (union_subset win inc) r cb db
  obtain ⟨g,e,m⟩ := h.exterior_harmonic o oo co w cw (EventuallyEq.trans eq ew) dw
  refine ⟨g,m,fun y hy => ?_⟩
  rw [e,near hy,Pi.sub_apply,add_sub_cancel]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticRequirement

/-! # Choosing a narrow shell to control the maximum field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl


namespace Persist.GraphMetric.Conduction
open scoped NNReal
open CurvedFace Frequency CoilControl.SmoothBoundary AmbientShift TraceProduct
open scoped RealInnerProductSpace ContDiff


/-- The shell-side trace at the outer face lies below the maximum
inner shell-side trace up to an arbitrary squared-field allowance.
The comparison is in unnormalized reference units. -/
def NarrowSquare (δ : ℝ) (i o : CurvedFace) (l : ℝ) : Prop :=
  (∀ x ∈ range i.toTestFace.map, ContinuousAt i.Y x) →
  ∃ u : Plane, ∀ y ∈ closure (core o.R o.z) \ core i.R i.z,
    (l*‖i.Y y‖)^2 < (l*‖i.Y (i.toTestFace.map u)‖)^2 + δ

/-- The tolerance can be imposed by narrowing the shell, jointly
with any other condition obtained through narrowing. -/
theorem narrow_square {C : CurvedFace → CurvedFace → ℝ → Prop} {δ : ℝ}
    (hc : ByNarrowing C) (pd : 0 < δ) :
    ByNarrowing (fun i o l => C i o l ∧ NarrowSquare δ i o l) := by
  intro i l oi pl
  obtain ⟨W,ow,iw,ok⟩ := hc i l oi pl
  by_cases c : ∀ x ∈ range i.toTestFace.map, ContinuousAt i.Y x
  · let f : Space → ℝ := fun y => (l * ‖i.Y y‖)^2
    have ct (x) (hx : x ∈ range i.toTestFace.map) : ContinuousAt f x :=
      (continuousAt_const.mul (c _ hx).norm).pow 2
    have cp : IsCompact (range i.toTestFace.map) := i.emb.periodicTorus.isCompact_range_torusMap
    obtain ⟨_,⟨u,rfl⟩,m⟩ := cp.exists_isMaxOn (range_nonempty _)
      (show ContinuousOn f _ from fun x hx => (ct x hx).continuousWithinAt)
    let S := {y | f y < f (i.toTestFace.map u) + δ}
    have incl : range i.toTestFace.map ⊆ interior S := by
      intro x hx
      exact mem_interior_iff_mem_nhds.mpr ((ct x hx).eventually
        (gt_mem_nhds ((show f x ≤ f (i.toTestFace.map u) from m hx).trans_lt
          (lt_add_of_pos_right _ pd))))
    exact ⟨W ∩ interior S,ow.inter isOpen_interior,subset_inter iw incl,fun o h =>
      ⟨ok o (h.trans inter_subset_left),fun _ =>
        ⟨u,fun _ hy => interior_subset (h hy).2⟩⟩⟩
  exact ⟨W,ow,iw,fun o h => ⟨ok o h,fun k => (c k).elim⟩⟩

/-- Compare the two actual reference traces using the single
middle vacuum field. -/
theorem narrow_traces {i o : CurvedFace} {μ p q δ l : ℝ} {U V D : Set Space}
    (r : ReferenceStack i o l μ p q U V D) (n : NarrowSquare δ i o l) :
    ∃ u : Plane, ∀ z : Plane,
      (l*‖o.X (o.toTestFace.map z)‖)^2 < (l*‖i.Y (i.toTestFace.map u)‖)^2 + δ := by
  obtain ⟨u,h⟩ := n fun x hx => (r.vg.analyticOnNhd x (r.dom.inside hx).2).continuousAt
  refine ⟨u,fun z => ?_⟩
  rw [r.same]
  apply h
  exact ⟨by rw [o.closure_core_eq r.oo]; exact Or.inr (mem_range_self z),
    fun hy => pathComponentIn_subset (r.nest (subset_closure hy)) (mem_range_self z)⟩

end Persist.GraphMetric.Conduction
end PlasmaLean.Circular.Construction.Flow

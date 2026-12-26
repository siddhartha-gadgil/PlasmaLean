/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphFarRecovery
public import PlasmaLean.Design.CircularMovingGraphWeakHarmonic
public import PlasmaLean.Design.CircularMovingGraphClassical

/-! # Joining two representatives on an open overlap -/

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

theorem join_representatives {A E : Set Space} (op : IsOpen A) (oe : IsOpen E)
    (cover : ∀ y, y ∈ A ∨ y ∈ E) (ext : E ⊆ U)
    {P Q Z : Space → Space} (p : ContDiffOn ℝ 1 P A) (q : ContDiff ℝ 1 Q)
    (a : ∀ᵐ y ∂volume.restrict U, y ∈ A → P y = Z y)
    (b : Q =ᵐ[volume.restrict E] Z)
    (d : ∀ y ∈ interior U ∩ A, fieldDiv P y = 0)
    (e : ∀ y ∈ E, fieldDiv Q y = 0) :
    ∃ W : Space → Space, ContDiff ℝ 1 W ∧ (Z =ᵐ[volume.restrict U] W) ∧
      (∀ y ∈ interior U, fieldDiv W y = 0) ∧ EqOn W P A := by
  classical
  have same : EqOn P Q (A ∩ E) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (op.inter oe)
      (p.continuousOn.mono inter_subset_left) q.continuous.continuousOn
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (inter_subset_right.trans ext) a,
      ae_restrict_of_ae_restrict_of_subset inter_subset_right b,
      ae_restrict_mem (op.inter oe).measurableSet] with x hx he m
    exact (hx m.1).trans he.symm
  let W := A.piecewise P Q
  have l (x) (m : x ∈ A) : W =ᶠ[𝓝 x] P := by
    filter_upwards [op.mem_nhds m] with y hy
    exact piecewise_eq_of_mem _ _ _ hy
  have r (x) (m : x ∈ E) : W =ᶠ[𝓝 x] Q := by
    filter_upwards [oe.mem_nhds m] with y hy
    by_cases t : y ∈ A
    · exact (l y t).self_of_nhds.trans (same ⟨t,hy⟩)
    exact piecewise_eq_of_notMem _ _ _ t
  refine ⟨W,contDiff_iff_contDiffAt.mpr ?_,?_,?_,fun x m => (l x m).self_of_nhds⟩
  · intro x
    rcases cover x with m|m
    · exact (p.contDiffAt (op.mem_nhds m)).congr_of_eventuallyEq (l x m)
    exact q.contDiffAt.congr_of_eventuallyEq (r x m)
  · filter_upwards [a,ae_restrict_of_ae ((ae_restrict_iff' oe.measurableSet).mp b)]
      with x hx he
    rcases cover x with m|m
    · exact ((l x m).self_of_nhds.trans (hx m)).symm
    exact ((r x m).self_of_nhds.trans (he m)).symm
  · intro x hx
    rcases cover x with m|m
    · rw [fieldDiv,(l x m).fderiv_eq]
      exact d x ⟨hx,m⟩
    rw [fieldDiv,(r x m).fderiv_eq]
    exact e x m

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

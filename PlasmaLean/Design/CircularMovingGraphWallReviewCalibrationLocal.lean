/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationPlaced

/-! # Finite-order localization near a compact set -/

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

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

namespace CollarField
open Geometry Audit.Custom
open CoilControl.Newtonian Newtonian.Smooth
open Fields.QSRank AmbientShift

variable {U D N : Set Space} {x : Space} {B X : Space → Space} {u v d : Space → ℝ}
    {i : CurvedFace} {Ψ : Space ≃ₜ Space} {b : Audit.Custom.Normal Ψ i}

theorem localized {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} {S : Set Space} {n : ℕ}
    (cp : IsCompact S) (o : IsOpen U) (m : S ⊆ U)
    (h : ∀ x ∈ S, ContDiffAt ℝ n f x) :
    ∃ g : Space → E, ContDiff ℝ n g ∧ HasCompactSupport g ∧
      tsupport g ⊆ U ∧ ∀ x ∈ S, g =ᶠ[𝓝 x] f := by
  let D := {x | ContDiffAt ℝ n f x}
  have s : S ⊆ interior D :=
    fun x hx => mem_interior_iff_mem_nhds.mpr ((h x hx).eventually (by simp))
  obtain ⟨δ,pδ,hδ⟩ := cp.exists_cthickening_subset_open (o.inter isOpen_interior)
    (subset_inter m s)
  obtain ⟨χ,smooth,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := n)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' pδ (half_lt_self pδ) S)
  have subχ : tsupport χ ⊆ cthickening δ S := by
    unfold tsupport
    rw [supp]
    exact closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  have comp : HasCompactSupport χ := cp.cthickening.of_isClosed_subset (isClosed_tsupport χ) subχ
  refine ⟨χ • f,contDiff_iff_contDiffAt.mpr ?_,comp.smul_right,
    (tsupport_smul_subset_left _ _).trans (subχ.trans (hδ.trans inter_subset_left)),?_⟩
  · intro x
    by_cases hx : x ∈ tsupport χ
    · have c : ContDiffAt ℝ n f x := interior_subset (hδ (subχ hx)).2
      exact (show ContDiff ℝ n χ by simpa using smooth).contDiffAt.smul c
    apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [show χ y = 0 from hy]
  · intro x hx
    have r : x ∈ thickening (δ/2) S := self_subset_thickening (half_pos pδ) S hx
    filter_upwards [isOpen_thickening.mem_nhds r] with y hy
    simp [(one y).mp (thickening_subset_cthickening _ _ hy)]

theorem compact_germ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} {n : ℕ} (h : ContDiffAt ℝ n f x) :
    ∃ g : Space → E, ContDiff ℝ n g ∧ HasCompactSupport g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨g,c,k,_,e⟩ := localized (isCompact_singleton (x := x)) isOpen_univ (subset_univ _)
    (f := f) (n := n) (by simpa using h)
  exact ⟨g,c,k,e _ (mem_singleton _)⟩

end CollarField

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

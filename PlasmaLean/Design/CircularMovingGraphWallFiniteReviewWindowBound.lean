/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewWindow
public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewLocal

/-! # Uniform first-order estimates for arbitrary smooth cutoffs -/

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

namespace Audit
open FiniteLift WallVacuum

namespace Custom

variable {Ψ : Space ≃ₜ Space} {i : CurvedFace}

namespace Collar

variable (L : Collar Ψ i)

/-- The lift and its derivatives vanish off the closed band. -/
theorem support (h : RegularMove Ψ) {f : Label} (hf : Periodic f) :
    tsupport (L.lift f) ⊆ L.active :=
  closure_minimal (fun _ hx => by_contra fun hn => hx (L.inactive hf hn)) (L.compact h).isClosed

/-- The compact band controls global second differentiability, including the rim. -/
theorem smooth (h : RegularMove Ψ) {f : Label} (hf : Fourth f) :
    ContDiff ℝ 2 (L.lift f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ L.active
  · obtain ⟨T,c,e⟩ := L.charts hx
    have cn : ContDiff ℝ 2 (movedNormal Ψ i) := (h.normal_smooth i).of_le (by norm_num)
    have cw : ContDiff ℝ 2 L.window := L.good.smooth.of_le (by simp)
    apply (((hf.smooth.of_le (by norm_num : (2:ℕ∞ω) ≤ 4)).contDiffAt.comp x c.snd).smul
      ((cw.contDiffAt.comp x c.fst).smul (cn.contDiffAt.comp x c.snd))).congr_of_eventuallyEq
    filter_upwards [e] with y hy
    exact (congrArg (L.lift f) hy.2.symm).trans (L.evaluate hf.periodic _ hy.1.le)
  · exact (show ContDiffAt ℝ 2 (0 : Space → Space) x from contDiffAt_const).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun k => hx (L.support h hf.periodic k)))

/-- The first derivatives are bounded with a constant chosen before the height. -/
theorem cost (h : RegularMove Ψ) :
    ∃ C ≥ (0 : ℝ), ∀ f, Fourth f → ∀ y,
      ‖L.lift f y‖ + ‖fderiv ℝ (L.lift f) y‖ ≤ C * size 1 f := by
  let Z := fun ξ => L.lift ξ
  obtain ⟨B,pB,hB⟩ := Fourth.uniform_bound (Z := Z) (L.compact h) (by
    intro y hy
    obtain ⟨T,c,e⟩ := L.charts hy
    have cn : ContDiff ℝ 2 (movedNormal Ψ i) := (h.normal_smooth i).of_le (by norm_num)
    have cw : ContDiff ℝ 2 L.window := L.good.smooth.of_le (by simp)
    apply Fourth.local_bound c.snd ((cw.contDiffAt.comp y c.fst).smul (cn.contDiffAt.comp y c.snd))
    filter_upwards [e] with z hz
    intro ξ per
    exact (congrArg (Z ξ) hz.2.symm).trans (L.evaluate per _ hz.1.le))
  refine ⟨B,pB,fun f hf y => ?_⟩
  by_cases hy : y ∈ L.active
  · exact interior_subset (s := Fourth.bounded Z B) (hB hy) f hf
  · have e : L.lift f =ᶠ[𝓝 y] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun k => hy (L.support h hf.periodic k))
    rw [e.eq_of_nhds,e.fderiv_eq,fderiv_zero,Pi.zero_apply,Pi.zero_apply,norm_zero,
      norm_zero,add_zero]
    exact mul_nonneg pB (size_nonneg _ _)

end Collar

end Custom
end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

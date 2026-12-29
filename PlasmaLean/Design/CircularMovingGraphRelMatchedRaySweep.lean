/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayDensity

/-! # The exact divergence of the segment integral -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Space → Space → E}

/-- Integrate the density including both regular endpoints. -/
def sweep (g : Space → Space → E) (z : Space) :=
  ∫ s in Icc (0:ℝ) 1, mix g (s,z)

theorem Localized.swap_smooth (d : Localized g) :
    ContDiff ℝ ∞ (fun p : Space × ℝ => mix g (p.2,p.1)) :=
  d.mix_smooth.comp (contDiff_snd.prodMk contDiff_fst)

theorem Localized.sweep_smooth (d : Localized g) :
    ContDiff ℝ ∞ (sweep g) := by
  rw [← contDiffOn_univ]
  exact ContDiffOn.parametric_integral (f := fun z s => mix g (s,z)) isOpen_univ
    isCompact_Icc Subset.rfl d.swap_smooth.contDiffOn isCompact_Icc.measure_lt_top.ne

theorem Localized.time_integrable (d : Localized g) (z : Space) :
    IntegrableOn (fun s => mix g (s,z)) (Icc (0:ℝ) 1) :=
  (d.mix_smooth.continuous.comp
    (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact isCompact_Icc

variable {G : Space → Space → Space} {w : Space → Space → ℝ}

theorem Localized.div_continuous (d : Localized G) (z : Space) :
    Continuous (fun t => fieldDiv (fun x => mix G (t,x)) z) := by
  let i := ContinuousLinearMap.inr ℝ ℝ Space
  have eq (t : ℝ) : fieldDiv (fun x => mix G (t,x)) z =
      traceMap ((fderiv ℝ (mix G) (t,z)).comp i) := by
    have h : HasFDerivAt (fun x => (t,x)) i z :=
      (hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id z)
    have r := ((d.mix_smooth.differentiable (by simp)) _).hasFDerivAt.comp z h
    exact congrArg traceMap r.fderiv
  simp_rw [eq]
  exact traceMap.continuous.comp (((d.mix_smooth.continuous_fderiv (by simp)).comp
    (continuous_id.prodMk continuous_const)).clm_comp continuous_const)

/-- Endpoint formula with no weak derivative or boundary term left implicit. -/
theorem sweep_div (d : Localized G) (e : Localized w) (p : Paired G w) (z : Space) :
    fieldDiv (sweep G) z = mix w (1,z) - mix w (0,z) := by
  unfold sweep
  rw [compact_div isCompact_Icc (f := fun x t => mix G (t,x))
    (fun _ _ _ => d.swap_smooth.contDiffAt),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (e.mix_smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun t ht => density_equation d e p ht.2 z)
    ((d.div_continuous z).intervalIntegrable _ _)

theorem from_start (g : Space → Space → E) (z : Space) :
    mix g (0,z) = ∫ y, g z y := by
  rw [start g zero_lt_one]
  simp [slice,base]

theorem from_end (g : Space → Space → E) (z : Space) :
    mix g (1,z) = ∫ b, g b z := by
  rw [finish g zero_lt_one]
  simp [slice,base,Function.swap]

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

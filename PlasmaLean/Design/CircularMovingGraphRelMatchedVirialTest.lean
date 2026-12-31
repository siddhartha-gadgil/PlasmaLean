/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialMean

/-! # The convolved and initial magnetic curls agree on harmonic tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground InnerProductSpace
open scoped Classical
open Mollifier Mollifier.Residual LaunchStress

namespace Virial

variable {τ β : ℝ} {v : Device τ β} {r M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}

variable {ψ : Space → ℝ}

theorem test_integrable {Y : Space → Space} (s : ContDiff ℝ 1 ψ) (k : HasCompactSupport ψ)
    (m : LocallyIntegrable Y volume) (e : Space) :
    Integrable (fun x => fderiv ℝ ψ x (cross e (Y x))) := by
  have j : LocallyIntegrable (fun x => cross e (Y x)) volume :=
    local_action (crossBilinear e) m
  have c := s.continuous_fderiv one_ne_zero
  have l : Continuous (fun z : Space × Space => fderiv ℝ ψ z.1 z.2) :=
    (c.comp continuous_fst).clm_apply continuous_snd
  refine (j.integrable_smul_left_of_hasCompactSupport c.norm (k.fderiv ℝ).norm).norm.mono'
    (l.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk j.aestronglyMeasurable)) ?_
  filter_upwards with x
  rw [norm_smul,norm_norm]
  exact (fderiv ℝ ψ x).le_opNorm _

/-- A sheet and its convolution have equal moments for every test
harmonic throughout the closed smoothing tube. -/
theorem test_eq (u : Traces v) (p : 0 < r) (s : ContDiff ℝ 1 ψ)
    (k : HasCompactSupport ψ)
    (h : HarmonicOnNhd ψ (cthickening r (outsideRegion v))) (e : Space) :
    (∫ x, fderiv ℝ ψ x (cross e (smoothField r (selfField v) x - selfField v x))) = 0 := by
  let F := smoothField r (selfField v)
  have c : ContDiff ℝ 1 F := (smooth_field p (self_local v)).of_le (by simp)
  have T (x) : fderiv ℝ ψ x (cross e (F x)) =
      fieldDiv (Mollifier.test e ψ F) x + ψ x * ⟪e,sheetCurrent r (sheets v) u.weight x⟫ := by
    have a := c.differentiable one_ne_zero x
    have g : DifferentiableAt ℝ (fun y => cross e (F y)) x :=
      (crossBilinear e).differentiableAt.comp x a
    unfold Mollifier.test
    rw [fieldDiv_smul (s.differentiable one_ne_zero x) g,
      div_cross_const F x a e,show fieldCurl F x = _ from u.curl p x]
    simp [QSRank.along]
  have i := test_integrable s k c.continuous.locallyIntegrable e
  have b := test_integrable s k (self_local v) e
  have j := test_smooth c s e
  have t := test_compact k e F
  have l := integrable_fieldDiv j t.isCompact (fun _ m => image_eq_zero_of_notMem_tsupport m)
  have z : Integrable (fun x => ψ x * ⟪e,sheetCurrent r (sheets v) u.weight x⟫) := by
    apply (i.sub l).congr
    filter_upwards with x
    dsimp only [Pi.sub_apply]
    rw [T,add_sub_cancel_left]
  have w (x) : cross e (F x - selfField v x) = cross e (F x) - cross e (selfField v x) :=
    map_sub (crossBilinear e) _ _
  change (∫ x, fderiv ℝ ψ x (cross e (F x - selfField v x))) = 0
  simp_rw [w,map_sub]
  rw [integral_sub i b,u.ampere ψ s k e,← sheet_mean u p s.continuous k h e]
  simp_rw [T]
  rw [integral_add l z,integral_fieldDiv_eq_zero j t,zero_add,sub_self]

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

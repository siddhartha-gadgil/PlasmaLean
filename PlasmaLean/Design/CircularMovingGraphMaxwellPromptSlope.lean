/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptDetector

/-! # Integration along a ray for compact magnetic tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

namespace Prompt

variable {A B : Space → Space}

theorem beam_meas (c : ContDiff ℝ 1 A) (m : MemLp B 2 volume) (r : ℝ) (θ : Ray) :
    AEStronglyMeasurable (beam B A r θ) ∧
      AEStronglyMeasurable (derivative B A r θ) := by
  have d := c.continuous_fderiv one_ne_zero
  exact ⟨m.aestronglyMeasurable.inner (𝕜:=ℝ)
    (show Continuous (fun x => A (x - r • (θ:Space))) by fun_prop).aestronglyMeasurable,
    m.aestronglyMeasurable.inner (𝕜:=ℝ)
      (show Continuous (fun x => fderiv ℝ A (x - r • (θ:Space)) (θ:Space)) by
        fun_prop).aestronglyMeasurable⟩

theorem detector_int (c : ContDiff ℝ 1 A) (k : HasCompactSupport A)
    (m : MemLp B 2 volume) (r : ℝ) (θ : Ray) :
    Integrable (beam B A r θ) ∧ Integrable (derivative B A r θ) := by
  obtain ⟨b,i,h⟩ := majorant c k m r
  have a := beam_meas c m r θ
  exact ⟨i.mono' a.1 (ae_of_all _ fun x => (h x r (mem_ball_self one_pos) θ).1),
    i.mono' a.2 (ae_of_all _ fun x => (h x r (mem_ball_self one_pos) θ).2)⟩

theorem slope_continuous (c : ContDiff ℝ 1 A) (k : HasCompactSupport A)
    (m : MemLp B 2 volume) :
    Continuous (fun z : ℝ × Ray => slope B A z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  obtain ⟨b,i,h⟩ := majorant c k m v.1
  apply continuousAt_of_dominated (F:=fun z : ℝ × Ray => derivative B A z.1 z.2)
    (Eventually.of_forall fun z => (beam_meas c m _ _).2) _ i
  · have d := c.continuous_fderiv one_ne_zero
    filter_upwards with x
    unfold derivative
    fun_prop
  filter_upwards [continuous_fst.continuousAt.eventually (ball_mem_nhds v.1 one_pos)]
    with z hz
  exact ae_of_all _ fun x => (h x _ hz z.2).2

theorem averaged_deriv (c : ContDiff ℝ 1 A) (k : HasCompactSupport A)
    (m : MemLp B 2 volume) (t : ℝ) (θ : Ray) :
    HasDerivAt (fun s => ∫ x, beam B A s θ x) (-slope B A t θ) t := by
  obtain ⟨b,i,h⟩ := majorant c k m t
  rw [slope,← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun r => beam B A r θ) (F':=fun r x => -derivative B A r θ x)
    (ball_mem_nhds t one_pos) (Eventually.of_forall fun r => (beam_meas c m _ _).1)
    (detector_int c k m t θ).1 (beam_meas c m t θ).2.neg ?_ i
    (ae_of_all _ fun x r _ => beam_deriv c r θ x)).2
  filter_upwards with x r hr
  rw [norm_neg]
  exact (h x r hr θ).2

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

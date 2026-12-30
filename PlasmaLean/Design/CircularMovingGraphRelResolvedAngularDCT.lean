/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularWeights

/-! # Strong L² convergence from a common majorant -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {ι X : Type} [MeasurableSpace X] {m : Measure X}
  {l : Filter ι} [l.IsCountablyGenerated]


theorem square_integral {F : X → ℝ} (f : MemLp F 2 m) :
    (eLpNorm F 2 m).toReal ^ 2 = ∫ z, F z ^ 2 ∂m := by
  rw [← Lp.norm_toLp _ f,← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp] with z hz
  rw [hz,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem strong_zero {F : ι → X → ℝ} {b : X → ℝ} (s : MemLp b 2 m)
    (a : ∀ᶠ i in l, AEStronglyMeasurable (F i) m)
    (h : ∀ᶠ i in l, ∀ᵐ z ∂m, |F i z| ≤ b z)
    (c : ∀ᵐ z ∂m, Tendsto (fun i => F i z) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (F i) 2 m) l (𝓝 0) := by
  have j : Tendsto (fun i => ∫ z, F i z ^ 2 ∂m) l (𝓝 0) := by
    rw [← integral_zero X ℝ (μ := m)]
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ s.integrable_sq ?_
    · exact a.mono fun i u => u.pow 2
    · filter_upwards [h] with i hi
      filter_upwards [hi] with z hz
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs (F i z)]
      exact pow_le_pow_left₀ (abs_nonneg _) hz 2
    · filter_upwards [c] with z hz
      simpa using hz.pow 2
  have y := ENNReal.tendsto_ofReal j.sqrt
  rw [Real.sqrt_zero,ENNReal.ofReal_zero] at y
  refine y.congr' ?_
  filter_upwards [a,h] with i ai hi
  have u : MemLp (F i) 2 m := by
    refine s.mono ai ?_
    filter_upwards [hi] with z hz
    exact hz.trans (le_abs_self _)
  rw [← square_integral u,Real.sqrt_sq ENNReal.toReal_nonneg,ENNReal.ofReal_toReal u.eLpNorm_lt_top.ne]

theorem strong_diff {F : ι → X → ℝ} {b G : X → ℝ} (s : MemLp b 2 m)
    (a : ∀ᶠ i in l, AEStronglyMeasurable (F i) m)
    (d : AEStronglyMeasurable G m)
    (h : ∀ᶠ i in l, ∀ z, |F i z| ≤ b z)
    (g : ∀ z, |G z| ≤ b z)
    (c : ∀ z, Tendsto (fun i => F i z) l (𝓝 (G z))) :
    Tendsto (fun i => eLpNorm (F i - G) 2 m) l (𝓝 0) := by
  refine strong_zero (s.add s) (a.mono fun i ai => ai.sub d) ?_ ?_
  · exact h.mono fun i hi => Eventually.of_forall fun z =>
      (abs_sub _ _).trans (add_le_add (hi z) (g z))
  · exact Eventually.of_forall fun z => by simpa using (c z).sub_const (G z)

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

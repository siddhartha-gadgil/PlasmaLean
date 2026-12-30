/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularCooling

/-! # The cold-edge normal coefficient has a uniform sign -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset.Velocity
open Flight.Species Kernel
variable {l : ℝ}



def edgePressure (g s : ℝ) := 28.8*s + s*(1-s)*g/2
def edgeSlope (g s : ℝ) := 28.8 + (1-2*s)*g/2

def normal (b : Mixture) (g s : ℝ) :=
    edgeSlope g s * (ZB b (cold s) - Z b (cold s)) -
      (28.8 + (1-s)*g/2) * (s * deriv cold s * deriv (Z b) (cold s))

theorem edge_derivative (g s : ℝ) :
    HasDerivAt (edgePressure g) (edgeSlope g s) s := by
  have h := (hasDerivAt_id' s)
  convert (h.const_mul 28.8).add (((h.mul (h.const_sub 1)).mul_const g).div_const 2) using 1
  · rfl
  simp only [edgeSlope]
  ring

theorem normal_eq (b : Mixture) (g : ℝ) {s : ℝ} (h : s ∈ Ioo (0:ℝ) (1/4)) :
    normal b g s = ZB b (cold s) * deriv (edgePressure g) s -
      deriv (fun s => edgePressure g s * Z b (cold s)) s := by
  have d := ((smooth_Z b).differentiable (by simp) (cold s)).hasDerivAt
  have e := d.comp s (scale_derivative h).differentiableAt.hasDerivAt
  change normal b g s = _ - deriv (edgePressure g * (Z b ∘ cold)) s
  rw [(edge_derivative _ _).deriv,((edge_derivative g s).mul e).deriv]
  simp only [Function.comp_apply,normal,edgePressure]
  ring

theorem normal_limit (b : Mixture) (g : ℝ) :
    Tendsto (normal b g) (𝓝[>] 0) (𝓝 ((28.8 + g/2) * (ZB b 0 - Z b 0))) := by
  have t : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have v := ((smooth_ZB b).continuous.continuousAt.tendsto (x:=0)).comp scale_zero
  have w := ((smooth_Z b).continuous.continuousAt.tendsto (x:=0)).comp scale_zero
  have y := (((smooth_Z b).continuous_deriv (by simp)).continuousAt.tendsto (x:=0)).comp scale_zero
  have j := ((((t.const_mul 2).const_sub 1).mul_const g).div_const 2).const_add 28.8
  have h := (((t.const_sub 1).mul_const g).div_const 2).const_add 28.8
  unfold normal
  simpa only [Function.comp_def,edgeSlope,mul_zero,sub_zero,one_mul,zero_mul] using
    ((j.mul (v.sub w)).sub (h.mul (scaled_derivative_zero.mul y)))

theorem normal_sign {a : Preparation} {c N : ℝ} (z : Zone a c N) (h : a.Sharp) :
    ∃ η > (0:ℝ), ∀ᶠ s in 𝓝[>] 0, ∀ g ≥ 0, normal (calibrated z) g s < -η := by
  let b := calibrated z
  let η := Z b 0 - ZB b 0
  have p : 0 < η := sub_pos.mpr (sign z h)
  refine ⟨η,p,?_⟩
  have q : (28.8 + (0:ℝ)/2) * (ZB b 0 - Z b 0) < -η := by unfold η at *; linarith
  have k : (28.8 + (1:ℝ)/2) * (ZB b 0 - Z b 0) < (28.8 + (0:ℝ)/2) * (ZB b 0 - Z b 0) :=
    by unfold η at *; linarith
  filter_upwards [(normal_limit b 0).eventually (eventually_lt_nhds q),
    ((normal_limit b 1).sub (normal_limit b 0)).eventually (eventually_lt_nhds (sub_neg.mpr k))]
    with s i j g a
  have f : normal b g s = normal b 0 s + g * (normal b 1 s - normal b 0 s) := by
    unfold normal edgeSlope
    ring
  exact lt_of_eq_of_lt f ((add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos a j.le)).trans_lt i)

end Resolved.Onset.Velocity

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

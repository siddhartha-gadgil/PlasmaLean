/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCut

/-! # Integrating exterior L¹ bounds against the smooth momentum test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

def moment (P : ℝ) (f : Total) := ∫ z, cut P z * ‖f z‖ ∂ν

def layer (P : ℝ) (f : Total) (t : ℝ) (z : Phase) :=
  if t < cut P z then ‖f z‖ else 0

theorem layer_int (P : ℝ) (f : Total) :
    Integrable (Function.uncurry (layer P f)) ((volume.restrict (Ioo (0:ℝ) 1)).prod ν) := by
  refine (integrable_const (μ:=volume.restrict (Ioo (0:ℝ) 1)) (1:ℝ) |>.mul_prod
    (L1.integrable_coeFn f).norm).mono' ?_ ?_
  · have c : Measurable (Function.uncurry (layer P f)) :=
      Measurable.ite (measurableSet_lt measurable_fst ((cut_cont P).measurable.comp measurable_snd))
        ((Lp.stronglyMeasurable f).measurable.comp measurable_snd).norm measurable_const
    exact c.aestronglyMeasurable
  filter_upwards with z
  simp only [Function.uncurry,layer,one_mul]
  split <;> simp

theorem layers (P : ℝ) (f : Total) :
    (∫ t in Ioo (0:ℝ) 1, ∫ z, layer P f t z ∂ν) = moment P f := by
  rw [integral_integral_swap (layer_int P f)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have j := cut_mem P z
  have a : (fun t => layer P f t z) = (Iio (cut P z)).indicator (fun _ => ‖f z‖) := by
    ext t
    simp [layer,Set.indicator]
  change (∫ t in Ioo (0:ℝ) 1, layer P f t z) = cut P z * ‖f z‖
  rw [a,setIntegral_indicator measurableSet_Iio,
    show Ioo (0:ℝ) 1 ∩ Iio (cut P z) = Ioo (0:ℝ) (cut P z) by
      ext t
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_le j.2⟩,h.2⟩⟩,
    setIntegral_const,Real.volume_real_Ioo_of_le j.1,sub_zero,smul_eq_mul]


open MomentumCut
variable {P r t : ℝ}

/-- Integration over one layer reproduces the exterior L¹ norm. -/
theorem single_layer (e : ∀ z : Phase, t < cut P z ↔ r < ‖z.2.2‖) (f : Total) :
    (∫ z, layer P f t z ∂ν) = ‖MomentumCut.tail 0 r f‖ := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [MomentumCut.tail_ae 0 r f] with z a
  have h : z ∈ MomentumCut.outside 0 r ↔ t < cut P z := by
    simpa [MomentumCut.outside] using (e z).symm
  rw [a]
  by_cases b : t < cut P z
  · rw [indicator_of_mem (h.mpr b)]
    simp [layer,b]
  rw [indicator_of_notMem (mt h.mp b)]
  simp [layer,b]

/-- Lift a uniform hard tail inequality through the smooth radial switch. -/
theorem moment_le (p : 0 ≤ P) {x y : Total} {C : ℝ}
    (h : ∀ r ≥ P, ‖MomentumCut.tail 0 r x‖ ≤ C * ‖MomentumCut.tail 0 r y‖) :
    moment P x ≤ C * moment P y := by
  rw [← layers,← layers,← integral_const_mul]
  apply integral_mono_ae (layer_int P x).integral_prod_left
    ((layer_int P y).integral_prod_left.const_mul C)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  obtain ⟨r,a,e⟩ := level_set p ht
  simp only [Function.uncurry]
  rw [single_layer e,single_layer e]
  exact h r a

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

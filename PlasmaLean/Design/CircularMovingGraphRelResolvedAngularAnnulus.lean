/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularDense

/-! # Density of tests supported on momentum annuli -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {F G : Phase → ℝ} {e R A B : ℝ} {D H I : Space → Space}


theorem truncate_zero {r : ℝ} (p : 0 < r) (F : Phase → ℝ) {z : Phase} (h : ‖z.2.2‖ ≤ r) :
    truncate r F z = 0 := by
  have d := (div_le_one (pow_pos p 2)).mpr (pow_le_pow_left₀ (norm_nonneg _) h 2)
  rw [truncate,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr d),zero_mul]

theorem truncate_tendsto (z : Phase) (h : z.2.2 ≠ 0) (F : Phase → ℝ) :
    Tendsto (fun r => (F - truncate r F) z) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  have p := norm_pos_iff.mpr h
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (half_pos p)).filter_mono
    nhdsWithin_le_nhds] with r a b
  have c : 0 < r := a
  have m : 1 ≤ ‖z.2.2‖^2/r^2 - 1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ (pow_pos c 2)]
    nlinarith [mul_le_mul_of_nonneg_left b.le c.le,mul_le_mul_of_nonneg_left b.le p.le]
  rw [Pi.sub_apply,truncate,Real.smoothTransition.one_of_one_le m,one_mul,sub_self]

theorem Smooth.truncate_strong (a : Smooth F) :
    Tendsto (fun r => eLpNorm (F-truncate r F) 2 ν) (𝓝[>] 0) (𝓝 0) := by
  refine strong_zero a.test.mem.norm
    (Eventually.of_forall fun r => (a.test.mem.sub
      (a.truncate_smooth r).test.mem).aestronglyMeasurable) ?_ ?_
  · refine Eventually.of_forall fun r => Eventually.of_forall fun z => ?_
    let j := Real.smoothTransition (‖z.2.2‖^2/r^2-1)
    have h : |1-j| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
      exact sub_le_self _ (Real.smoothTransition.nonneg _)
    change |F z - j * F z| ≤ ‖F z‖
    rw [← one_sub_mul,abs_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) h
  filter_upwards [ae_polar] with z hz
  exact truncate_tendsto z hz F

structure Annular (F : Phase → ℝ) : Prop extends Smooth F where
  inner : ∃ r > (0:ℝ), ∀ z, ‖z.2.2‖ ≤ r → F z = 0

theorem dense_annulus (m : MemLp F 2 ν) {ε : ℝ} (p : 0 < ε) :
    ∃ G : Phase → ℝ, Annular G ∧ Bound (F-G) ε := by
  obtain ⟨G,a,b⟩ := dense m (half_pos p)
  have h := Bound.exists_of_continuous (Eventually.of_forall fun r =>
      a.test.mem.sub (a.truncate_smooth r).test.mem) a.truncate_strong (half_pos p)
  obtain ⟨r,i,d⟩ := (h.and eventually_mem_nhdsWithin).exists
  refine ⟨truncate r G,⟨a.truncate_smooth r,r,d,fun _ => truncate_zero d G⟩,?_⟩
  simpa only [sub_add_sub_cancel,add_halves] using b.add i

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

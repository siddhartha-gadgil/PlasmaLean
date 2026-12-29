/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSlotIntegral

/-! # Smooth compact approximation in the species phase norm -/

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


structure Smooth (F : Phase → ℝ) : Prop where
  contDiff : ∀ i, ContDiff ℝ 2 (slot F i)
  compact : HasCompactSupport F

theorem Smooth.test (a : Smooth F) : TestProfile F :=
  ⟨fun i => (a.contDiff i).of_le (by norm_num),a.compact⟩

theorem dense (m : MemLp F 2 ν) {ε : ℝ} (p : 0 < ε) :
    ∃ G : Phase → ℝ, Smooth G ∧ Bound (F-G) ε := by
  have h : 0 < ε/3 := by positivity
  choose v c d b using fun i =>
    MemLp.exist_eLpNorm_sub_le (by simp) (by norm_num) (slot_mem m i) h
  have a : Smooth (merge v) := ⟨fun i => (d i).of_le (by simp),merge_compact c⟩
  have j := m.sub a.test.mem
  refine ⟨_,a,Bound.of_square j p.le ?_⟩
  rw [slot_square j]
  have z (i : Fin 6) : (∫ y, slot (F-merge v) i y ^ 2) ≤ (ε/3)^2 := by
    rw [← square_integral (slot_mem j i)]
    apply pow_le_pow_left₀ ENNReal.toReal_nonneg
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (b i)).trans_eq
      (ENNReal.toReal_ofReal h.le)
  refine (Finset.sum_le_sum fun i _ => z i).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin, nsmul_eq_mul]
  norm_num
  nlinarith [sq_nonneg ε]

/-- Remove only a small momentum ball. -/
def truncate (r : ℝ) (F : Phase → ℝ) (z : Phase) :=
  Real.smoothTransition (‖z.2.2‖^2/r^2-1) * F z

theorem Smooth.truncate_smooth (a : Smooth F) (r : ℝ) : Smooth (truncate r F) := by
  constructor
  · intro i
    have h : ContDiff ℝ 2 (fun z : Point => ‖z.2‖^2/r^2-1) := by
      simp only [← real_inner_self_eq_norm_sq]
      exact ((contDiff_snd.inner ℝ contDiff_snd).div_const (r^2)).sub contDiff_const
    exact (Real.smoothTransition.contDiff.comp h).mul (a.contDiff i)
  · refine a.compact.mono ?_
    intro z h
    by_contra e
    exact h (by rw [truncate,not_ne_iff.mp e,mul_zero])

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

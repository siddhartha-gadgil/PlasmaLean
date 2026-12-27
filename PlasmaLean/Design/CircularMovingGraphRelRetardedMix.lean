/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedInterchange
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffScalar

/-! # Transferring the regularizer to the final test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

variable (k : MaxwellGroup.Kernel) {a : Space → ℝ}

def mix (a : Space → ℝ) := convolution k.f a (ContinuousLinearMap.mul ℝ ℝ) volume

theorem smooth_mix (c : ContDiff ℝ 1 a) (h : HasCompactSupport a) :
    ContDiff ℝ 1 (mix k a) :=
  h.contDiff_convolution_right _ k.smooth.continuous.locallyIntegrable c

theorem compact_mix (h : HasCompactSupport a) : HasCompactSupport (mix k a) :=
  k.compact.convolution _ h

theorem mix_apply (a : Space → ℝ) (y l : Space) :
    mix k a (y-l) = ∫ x, k.f (x-y) * a (x-l) := by
  unfold mix
  rw [← convolution_flip,convolution_def,← integral_sub_right_eq_self _ l]
  apply integral_congr_ae
  filter_upwards with x
  change k.f (y-l-(x-l))*a (x-l) = _
  rw [sub_sub_sub_cancel_right,← k.even (x-y),neg_sub]

theorem mix_deriv (c : ContDiff ℝ 1 a) (h : HasCompactSupport a) (y l v : Space) :
    fderiv ℝ (mix k a) (y-l) v = ∫ x, k.f (x-y) * fderiv ℝ a (x-l) v := by
  let M := ContinuousLinearMap.mul ℝ ℝ
  have i := k.smooth.continuous.locallyIntegrable (μ:=(volume : Measure Space))
  have d := h.hasFDerivAt_convolution_right M i c (y-l)
  unfold mix
  rw [d.fderiv,convolution_precompR_apply M i (h.fderiv ℝ) (c.continuous_fderiv (by simp))]
  exact mix_apply k _ _ _


def doubled (y : Space) := mix k (fun x => k.f (x-y))

theorem doubled_ok {h : ℝ} (hk : k.UnitAt h) (y : Space) :
    ContDiff ℝ 1 (doubled k y) ∧ HasCompactSupport (doubled k y) ∧
      (∫ x, |doubled k y x|) = 1 := by
  have c : ContDiff ℝ 1 (fun x => k.f (x-y)) :=
    (k.smooth.of_le (by simp)).comp (contDiff_id.sub contDiff_const)
  have p : HasCompactSupport (fun x => k.f (x-y)) :=
    k.compact.comp_homeomorph (Homeomorph.subRight y)
  have l (x) : 0 ≤ doubled k y x := integral_nonneg fun w => mul_nonneg (hk.pos _) (hk.pos _)
  refine ⟨smooth_mix k c p,compact_mix k p,?_⟩
  simp_rw [abs_of_nonneg (l _)]
  unfold doubled mix
  rw [integral_convolution _ (k.smooth.continuous.integrable_of_hasCompactSupport k.compact)
    (c.continuous.integrable_of_hasCompactSupport p),integral_sub_right_eq_self,hk.mass]
  exact one_mul _

end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

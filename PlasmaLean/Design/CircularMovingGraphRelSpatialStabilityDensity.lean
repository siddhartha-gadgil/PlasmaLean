/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityNeutral

/-! # Spatial density ripples and the relative launch radius -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval

namespace Stability

variable {q : Fin 6 → ℝ} {M P R δ : ℝ} {w w' : Total}

/-- Scaling all species by a common measurable function of position
preserves neutrality. No regularity or derivative bound is required. -/
theorem ripple (s : Start q M P R w) (a : Space → ℝ) (ma : Measurable a)
    (d : ∀ x, |a x| ≤ δ) :
    ∃ w' : Total, Neutral q δ w w' ∧
      ⇑w' =ᵐ[ν] fun z => (1+a z.1)*w z := by
  have i : Integrable (fun z => (1+a z.1)*w z) ν :=
    (L1.integrable_coeFn w).bdd_mul
      (measurable_const.add (ma.comp measurable_fst)).aestronglyMeasurable
      (c:=1+δ) (Eventually.of_forall fun z =>
        (norm_add_le ..).trans (add_le_add (norm_one (α:=ℝ)).le (d _)))
  let w' := i.toL1 _
  have e : ⇑w' =ᵐ[ν] fun z => (1+a z.1)*w z := i.coeFn_toL1
  refine ⟨w',⟨?_,?_⟩,e⟩
  · filter_upwards [e] with z h
    refine ⟨?_,fun k => absurd (mem_univ z.1) k⟩
    rw [h,add_mul,one_mul,add_sub_cancel_left,abs_mul]
    exact mul_le_mul_of_nonneg_right (d _) (abs_nonneg _)
  filter_upwards [Measure.ae_ae_of_ae_prod e,s.neutral] with x hx hz
  unfold Species.density at hz ⊢
  rw [integral_congr_ae (hx.mono fun y j => congrArg (fun v => v*q y.1) j)]
  simp only [mul_assoc]
  rw [integral_const_mul,hz,mul_zero]

/-- Positive support makes a constant nonzero ripple a genuine launch
change. Any smaller relative radius rejects it. -/
theorem sharp {a : ℝ} (eq : ⇑w' =ᵐ[ν] fun z => (1+a)*w z)
    (h : Neutral q δ w w') (seed : w ≠ 0) : |a| ≤ δ := by
  by_contra! f
  apply seed
  apply Lp.ext
  filter_upwards [eq,h.near,Lp.coeFn_zero ℝ 1 ν] with z p l e
  rw [e,Pi.zero_apply]
  by_contra n
  have k := l.1
  rw [p,add_mul,one_mul,add_sub_cancel_left,abs_mul] at k
  exact (mul_lt_mul_of_pos_right f (abs_pos.mpr n)).not_ge k

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayBack

/-! # The inverse-power factors stay bounded after endpoint exchange -/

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


variable {ψ θ : Space → ℝ} {f : Space → Space} {K : Set Space} {C r M t : ℝ}
  {v b : Space}

theorem back_fibre (a : Anchor ψ) (h : Load f) (s : tsupport f ⊆ K)
    (k : KernelBound ψ K C) (g : Along ψ θ f r M)
    (hv : ‖v‖ ≤ 1) (hb : b ∈ tsupport ψ) (z : Space) :
    (∫ t in times, ‖piece (Function.swap (tensor ψ f v)) z (b,t)‖) ≤
      16*C * (M*r*θ z) ∧
    (∫ t in times, ‖fderiv ℝ (fun x => piece (Function.swap (tensor ψ f v)) x (b,t)) z‖) ≤
      16*C * (M + M*r*θ z) := by
  obtain ⟨p,q⟩ := (h.tensor_local a v).flip.fibre z b
  have l : Integrable (fun t => ‖f (base t z b)‖) (volume.restrict times) :=
    ((h.smooth.continuous.comp_continuousOn (base_continuous z b)).norm
      ).integrableOn_compact time_compact
  have e : Integrable (fun t => ‖fderiv ℝ f (base t z b)‖) (volume.restrict times) :=
    (((h.smooth.continuous_fderiv (by simp)).comp_continuousOn
      (base_continuous z b)).norm).integrableOn_compact time_compact
  have n : 0 ≤ 16*C := by have := k.nonneg; positivity
  constructor
  · apply (setIntegral_mono_on p (l.const_mul (16*C)) time_compact.measurableSet
      (fun _ ht => (back_piece a h s k hv hb ht z).1)).trans
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (g.value b hb z) n
  · apply (setIntegral_mono_on q ((e.add l).const_mul (16*C)) time_compact.measurableSet
      (fun _ ht => (back_piece a h s k hv hb ht z).2)).trans
    rw [integral_const_mul]
    simp only [Pi.add_apply,integral_add e l]
    exact mul_le_mul_of_nonneg_left (add_le_add (g.derivative b hb z) (g.value b hb z)) n

theorem back_average (a : Anchor ψ) (h : Load f) (s : tsupport f ⊆ K)
    (k : KernelBound ψ K C) (g : Along ψ θ f r M) (hv : ‖v‖ ≤ 1) (z : Space) :
    ‖average (tsupport ψ) (Function.swap (tensor ψ f v)) z‖ ≤
      volume.real (tsupport ψ) * (16*C * (M*r*θ z)) ∧
    ‖fderiv ℝ (average (tsupport ψ) (Function.swap (tensor ψ f v))) z‖ ≤
      volume.real (tsupport ψ) * (16*C * (M + M*r*θ z)) := by
  have c := a.compact.isCompact
  have b := average_estimate (h.tensor_local a v).flip c
    (m:=fun _ => 16*C * (M*r*θ z)) (n:=fun _ => 16*C * (M + M*r*θ z))
    (integrableOn_const c.measure_lt_top.ne) (integrableOn_const c.measure_lt_top.ne)
    (fun _ hb => back_fibre a h s k g hv hb z)
  simpa only [setIntegral_const,smul_eq_mul] using b

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

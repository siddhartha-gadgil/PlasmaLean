/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragAge

/-! # Additional counts between the two channels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

namespace Drag

variable {t H L D y z τ c e : ℝ} {g E F : ℝ → ℝ}

theorem count_lower (w : Windows H L D t) (j : History g t)
    (m : Measurable E) (n : Measurable F)
    (p : ∀ u ∈ Ico 0 t, y < E u → z < F u)
    (r : ∀ u ∈ Ico H (H+D), z < F u ∧ E u ≤ y) :
    D*g H ≤ count t z F g - count t y E g := by
  have sub : Ico H (H+D) ⊆ Ico 0 t := Ico_subset_Ico w.first.le w.inside
  have f : IntegrableOn (fun _ : ℝ => g H) (Ico 0 t) :=
    integrableOn_const measure_Ico_lt_top.ne
  have a := j.finite_channel (y:=y) m
  have b := j.finite_channel (y:=z) n
  unfold count
  rw [← integral_sub b a]
  calc
    _ = ∫ u in Ico 0 t, (Ico H (H+D)).indicator (fun _ => g H) u := by
      rw [setIntegral_indicator measurableSet_Ico,inter_eq_self_of_subset_right sub,
        interval_const (le_add_of_nonneg_right w.extra.le),add_sub_cancel_left]
    _ ≤ _ := by
      apply setIntegral_mono_on (f.indicator measurableSet_Ico)
        (b.sub a) measurableSet_Ico
      intro u h
      rw [Pi.sub_apply]
      by_cases k : u ∈ Ico H (H+D)
      · rw [indicator_of_mem k,channel_inside (r u k).1,channel_outside (r u k).2,sub_zero]
        exact j.mono w.mem h k.1
      rw [indicator_of_notMem k,sub_nonneg]
      rcases lt_or_ge y (E u) with v|v
      · rw [channel_inside v, channel_inside (p u h v)]
      rw [channel_outside v]
      exact j.nn z F h

/-- The two energy estimates need not coincide. They are compared with
the same physical energy along the trajectory. -/
structure Resolution (τ c e t : ℝ) (E : ℝ → ℝ) : Prop where
  measurable : Measurable E
  error : ∀ u ∈ Ico 0 t, |E u - energy τ c e u| ≤ 200

theorem exact_resolution : Resolution τ c e t (energy τ c e) :=
  ⟨energy_continuous.measurable,fun _ _ => by simp⟩

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

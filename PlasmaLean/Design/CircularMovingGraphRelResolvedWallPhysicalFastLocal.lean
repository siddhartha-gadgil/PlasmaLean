/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastUniform

/-! # Small bulk mass on every translated window before the stop -/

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

open Discrepancy Discrepancy.Comparison
open Average (Spacetime)
open Pulse.Sample Pulse.Transport
open Pulse.Discrepancy.Uniform
open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction

variable {S A Q L : ℝ} {T : ℕ → ℝ} {f : ℕ → ℝ → Total}
    {c : ℕ → Space} {s : Sensors} {F : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {z : ℕ → ℕ} {X : Set Space}
    (w : Pulse.Frames T f S L c s F z)

include w

theorem frame_box (l : A ≤ S) (Q : ℝ) (X : Set Space) (i : Fin 6) (n : ℕ) :
    ∀ᵐ y ∂zone A X L,
      |Function.uncurry (shellDensity (shell Q) (aligned T F c z i n)) y| ≤ |s.v.M| := by
  have b : zone A X L ≤ Discrepancy.phase S L :=
    Measure.prod_mono (Measure.restrict_mono (show sectionSet A X ⊆ Pulse.slab S from
      fun _ h => Ioo_subset_Ioo_right l h.1) le_rfl) le_rfl
  filter_upwards [ae_mono b (w.box i n)] with y h
  rw [Function.uncurry,shellDensity,abs_mul,abs_of_nonneg h.1,abs_of_nonneg
    (show 0 ≤ shell Q y.2 from Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_right h.1 (Real.smoothTransition.le_one _)).trans
    (h.2.trans (le_abs_self _))

/-- Passing from uniform control in time to L¹ smallness on arbitrary
translated windows. Neither centres nor angular coefficients converge. -/
theorem frame_limit (a : A ∈ Ico 0 S) (k : IsCompact X)
    (b : ∀ η > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc 0 (T n),
      ‖MomentumCut.tail 0 (Q+1) (f n t)‖ ≤ η) (i : Fin 6) :
    Tendsto (fun n => ∫ y,
      |Function.uncurry (shellDensity (shell Q) (aligned T F c z i n)) y| ∂zone A X L)
      atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict (sectionSet A X)) := Comparison.section_finite A k
  have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) L)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  apply tendsto_order.mpr
  refine ⟨fun _ d => Eventually.of_forall fun n =>
    d.trans_le (integral_nonneg fun _ => abs_nonneg _),fun η hη => ?_⟩
  let J := η / (A+1)
  have p := a.1
  have pj : 0 < J := by unfold J; positivity
  filter_upwards [w.mono.tendsto_atTop.eventually (w.reach A a.2),
    w.mono.tendsto_atTop.eventually (b J pj)] with n r d
  have m := shell_meas (shell_smooth Q) (w.joint i n)
  have h := Integrable.of_bound m.aestronglyMeasurable _ (frame_box w a.2.le Q X i n)
  have g := read_rep (F:=fun j => during (T (z n)) (F j (z n))) (c (z n))
    (fun j => rep_during (w.represents j (z n)))
  have v : A*J < η := by
    refine (mul_lt_mul_of_pos_right (lt_add_one _) pj).trans_eq ?_
    exact mul_div_cancel₀ η (by positivity)
  refine lt_of_le_of_lt (window (c:=c (z n)) (f:=f (z n)) i p k.measurableSet h ?_
    (fun t ht => d t (Icc_subset_Icc_right r ht))) v
  filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right r) le_rfl) g] with t ht
  filter_upwards [ht] with x hx
  exact hx i


end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

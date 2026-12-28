/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionAeProbe

/-! # The measure of side disagreement varies continuously with the normal -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {D O : Set Space} {X : Space} {g : Space → ℝ} {R H : ℝ}

/-- Dominated convergence for a cut compared with a fixed reference
on the compact detector support. The parameter can be a direction or
a physical scale approaching zero. -/
theorem masks {β : Type} {l : Filter β} [l.IsCountablyGenerated]
    (k : HasCompactSupport g) (d : IsCompact D)
    {B : β → Set Space} {C : Set Space}
    (m : ∀ b, MeasurableSet (B b)) (n : MeasurableSet C)
    (e : ∀ᵐ y ∂volume, ∀ᶠ b in l, y ∈ B b ↔ y ∈ C) :
    let f (V : Set Space) := volume.real (tsupport g ∩ {y | y ∈ D ↔ y ∈ V}ᶜ)
    Tendsto (fun b => f (B b)) l (𝓝 (f C)) := by
  let A (V : Set Space) := tsupport g ∩ {y | y ∈ D ↔ y ∈ V}ᶜ
  have a (V) (j : MeasurableSet V) : MeasurableSet (A V) :=
    (isClosed_tsupport g).measurableSet.inter
      ((show MeasurableSet {y | y ∈ D} from d.measurableSet).iff
        (show MeasurableSet {y | y ∈ V} from j)).compl
  let F (V : Set Space) := (A V).indicator (1 : Space → ℝ)
  let f := (tsupport g).indicator (1 : Space → ℝ)
  have j : Integrable f volume :=
    (integrable_indicator_iff (isClosed_tsupport g).measurableSet).mpr
      (integrableOn_const (IsCompact.measure_lt_top k).ne)
  have eq (V) (h : MeasurableSet V) : volume.real (A V) = ∫ y, F V y :=
    (integral_indicator_one (a V h)).symm
  intro _
  change Tendsto (fun b => volume.real (A (B b))) l (𝓝 (volume.real (A C)))
  simp_rw [fun b => eq (B b) (m b),eq C n]
  apply tendsto_integral_filter_of_dominated_convergence (F:=fun b => F (B b)) f
    (Eventually.of_forall fun b => (measurable_const.indicator (a _ (m b))).aestronglyMeasurable)
    _ j
  · filter_upwards [e] with y h
    apply tendsto_const_nhds.congr'
    filter_upwards [h] with b q
    classical
    simp [F,A,indicator_apply,q]
  filter_upwards with b
  filter_upwards with y
  have u : 0 ≤ F (B b) y := indicator_nonneg (fun _ _ => zero_le_one) _
  change ‖F (B b) y‖ ≤ f y
  rw [Real.norm_of_nonneg u]
  exact indicator_le_indicator_of_subset (show A (B b) ⊆ tsupport g from inter_subset_left)
    (show (0:Space → ℝ) ≤ 1 from fun _ => zero_le_one) y

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

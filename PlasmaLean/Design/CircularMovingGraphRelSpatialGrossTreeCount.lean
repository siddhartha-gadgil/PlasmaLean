/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCharge

/-! # The localized expected chord-oscillation count under joins -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {M : S → Measure Code} {B : S → Measure ℝ} {ε : ℝ}

def CountBound (δ : ℝ) (μ : Measure Code) (B : Measure ℝ) : Prop :=
  ∀ T : Set ℝ, MeasurableSet T → ∀ cap : ℕ,
    (∫⁻ u, (packCount δ T cap u : ℝ≥0∞) ∂μ) ≤ B T

def endpoints (D : Set Space) (y : SI.System W) (i : Fin 4) (h : Space → ℝ) : Measure ℝ :=
  (Splice.starts D y i h).map Prod.fst + (Splice.ends D y i h).map Prod.fst

theorem Basic.count (p : Basic D y i h μ) (d : 0 ≤ δ) (k : Around i h v δ) :
    CountBound δ μ (endpoints D y i h) := by
  intro T m cap
  have l := begin_meas (S := token) m
  have e := end_meas (S := token) m
  rw [endpoints,← p.starts,← p.ends,add_apply,
    Measure.map_apply measurable_fst m,Measure.map_apply measurable_fst m,
    Measure.map_apply left_meas (measurable_fst m),Measure.map_apply right_meas (measurable_fst m)]
  change _ ≤ μ (beginAt ⁻¹' T) + μ (endAt ⁻¹' T)
  rw [← one_mul (μ (beginAt ⁻¹' T)),← one_mul (μ (endAt ⁻¹' T)),
    ← lintegral_indicator_const l,← lintegral_indicator_const e,
    ← lintegral_add_left (measurable_const.indicator l)]
  apply lintegral_mono_ae
  filter_upwards [p.paths,p.aligned v δ k] with u j b
  have z := Nat.cast_le (α := ℝ≥0∞) |>.mpr (b.packCount_le (cap := cap) (T := T) d j)
  by_cases x : beginAt u ∈ T <;> by_cases y : endAt u ∈ T <;>
    simpa [indicator,x,y,one_add_one_eq_two] using z

theorem Family.count_join (p : Family D y i δ h g M) (j : Assembly D y i h M P)
    (e : 0 ≤ ε) (f : ∀ v, CountBound ε (M v) (B v)) :
    CountBound ε (P.map flatten) (∑ v, B v) := by
  intro T m cap
  have k : Measurable (fun u => (packCount ε T cap u : ℝ≥0∞)) :=
    (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp (packCount_meas ε T cap)
  rw [lintegral_map k flatten_meas]
  refine le_trans (b := ∫⁻ H, ∑ n ∈ Finset.range (Join.length H),
    (packCount ε T cap (entry H n) : ℝ≥0∞) ∂P) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [p.orderly j] with H b
    exact_mod_cast b.packCount_le (cap := cap) (T := T) e
  rw [j.observe k,pooled,lintegral_finsetSum_measure,sum_apply]
  exact Finset.sum_le_sum fun v _ => f v T m cap

theorem Family.count_immediate (p : Family D y i δ h g M) (j : Assembly D y i h M P)
    (e : 0 ≤ δ) :
    CountBound δ (P.map flatten) (∑ v : S, endpoints D y i (g v)) :=
  p.count_join j e fun v => (p.children v).count e (p.resolution.around v v.property)


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

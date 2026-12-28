/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeWeak

/-! # Separating live observations from held endpoints without any time regularity assumption -/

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
variable {N : ℕ → FiniteMeasure Code} {Q : FiniteMeasure Code}
    {a : Schedule} {L : Filter ℕ}

def whereAt (t : ℝ) (u : Code) := path u t

theorem whereAt_cont (t : ℝ) : Continuous (whereAt t) := path_at continuous_const

theorem held_point (t : ℝ) (A : Set Space)
    (p : Trajectory D (beginAt u) (endAt u) (path u)) :
    (whereAt t ⁻¹' A).indicator (1 : Code → ℝ≥0∞) u =
      (sight token t A).indicator 1 u +
      (Splice.left ⁻¹' (Ioi t ×ˢ A)).indicator 1 u +
      (Splice.right ⁻¹' (Iio t ×ˢ A)).indicator 1 u := by
  have a : u ∈ whereAt t ⁻¹' A ↔ path u t ∈ A := Iff.rfl
  have b : u ∈ Splice.left ⁻¹' (Ioi t ×ˢ A) ↔ t < beginAt u ∧ path u (beginAt u) ∈ A := Iff.rfl
  have c : u ∈ Splice.right ⁻¹' (Iio t ×ˢ A) ↔ endAt u < t ∧ path u (endAt u) ∈ A := Iff.rfl
  have m {B : Set Code} (n : u ∈ B ↔ path u t ∈ A) :
      (whereAt t ⁻¹' A).indicator (1 : Code → ℝ≥0∞) u = B.indicator 1 u := by
    by_cases k : path u t ∈ A
    · rw [indicator_of_mem (a.mpr k),indicator_of_mem (n.mpr k)]
    rw [indicator_of_notMem (mt a.mp k),indicator_of_notMem (mt n.mp k)]
  by_cases l : t < beginAt u
  · have e := (l.trans_le p.order).not_gt
    rw [indicator_of_notMem (show u ∉ sight token t A from fun w => l.not_ge w.1),
      indicator_of_notMem (mt (fun w => (c.mp w).1) e),zero_add,add_zero]
    exact m (b.trans (by rw [and_iff_right l,p.waiting t l.le]))
  by_cases k : endAt u < t
  · rw [indicator_of_notMem (show u ∉ sight token t A from fun w => k.not_ge w.2.1),
      indicator_of_notMem (mt (fun w => (b.mp w).1) l),zero_add,zero_add]
    exact m (c.trans (by rw [and_iff_right k,p.removed t k.le]))
  rw [indicator_of_notMem (mt (fun w => (b.mp w).1) l),
    indicator_of_notMem (mt (fun w => (c.mp w).1) k),add_zero,add_zero]
  exact m ⟨fun z => z.2.2,fun z => ⟨le_of_not_gt l,le_of_not_gt k,z⟩⟩

theorem held (p : ∀ᵐ u ∂μ, Trajectory D (beginAt u) (endAt u) (path u))
    (t : ℝ) {A : Set Space} (m : MeasurableSet A) :
    μ.map (whereAt t) A = μ (sight token t A) + μ.map Splice.left (Ioi t ×ˢ A) +
      μ.map Splice.right (Iio t ×ˢ A) := by
  have b : MeasurableSet (Ioi t ×ˢ A) := measurableSet_Ioi.prod m
  have e : MeasurableSet (Iio t ×ˢ A) := measurableSet_Iio.prod m
  have j {U : Set Code} (n : MeasurableSet U) :
      Measurable (U.indicator (1 : Code → ℝ≥0∞)) := measurable_const.indicator n
  rw [Measure.map_apply (whereAt_cont t).measurable m,
    Measure.map_apply left_meas b,Measure.map_apply right_meas e,
    ← lintegral_indicator_one (m.preimage (whereAt_cont t).measurable),
    ← lintegral_indicator_one (sight_meas token t m),
    ← lintegral_indicator_one (b.preimage left_meas),
    ← lintegral_indicator_one (e.preimage right_meas),
    ← lintegral_add_right _ (j (b.preimage left_meas)),
    ← lintegral_add_right _ (j (e.preimage right_meas))]
  exact lintegral_congr_ae (p.mono fun _ q => held_point t A q)

theorem same_site (q : Basic D y i h μ) (k : Basic D y i h ν) (e : t ∈ I) :
    μ.map (whereAt t) = ν.map (whereAt t) := by
  ext A m
  rw [held q.paths t m,held k.paths t m,q.starts,k.starts,q.ends,k.ends,
    q.active _ e _ m,k.active _ e _ m]

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

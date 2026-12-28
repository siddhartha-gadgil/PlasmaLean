/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeTracked
public import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral

/-! # Passing the full expected-count bound through weak convergence -/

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
variable {B : Measure ℝ} {T : Set ℝ}

theorem packCount_lsc (δ : ℝ) (T : Set ℝ) (cap : ℕ) :
    LowerSemicontinuous fun u => (packCount δ T cap u : ℝ≥0∞) := by
  intro u b l
  have k := (packed_open δ T _).mem_nhds
    (show Packed δ T (packCount δ T cap u) u from packCount_attained)
  exact Eventually.mono k fun _ p => l.trans_le (Nat.cast_le.mpr
    (le_packCount_iff.mpr ⟨packCount_bounded,p⟩))

theorem count_closed (δ : ℝ) (B : Measure ℝ) :
    IsClosed {Q : FiniteMeasure Code | CountBound δ (Q : Measure Code) B} := by
  let := TopologicalSpace.metrizableSpaceMetric Code
  unfold CountBound
  simp only [ofPred_forall]
  exact isClosed_iInter fun T => isClosed_iInter fun _ => isClosed_iInter fun c =>
    TauCeti.isClosed_setOfPred_lintegral_le_finiteMeasure (packCount_lsc δ T c) (B T)

theorem TrackedLimit.count [L.NeBot] (p : TrackedLimit a D y i h N L Q) (k : ℕ) :
    CountBound (a.radius k) (Q : Measure Code) (timing a D y i k 0 h) := by
  apply (count_closed _ _).mem_of_tendsto p.limit
  filter_upwards [p.grows (eventually_gt_atTop k)] with n r
  simpa only [Nat.zero_add] using (p.tracked n).counting k r

theorem CountBound.tail (p : CountBound δ μ B) (m : MeasurableSet T) (n : ℕ) :
    n * μ {u | Packed δ T n u} ≤ B T := by
  rw [← lintegral_indicator_const (packed_open δ T n).measurableSet]
  refine (lintegral_mono ?_).trans (p T m n)
  intro u
  simp only [indicator]
  split_ifs with k
  · exact Nat.cast_le.mpr (le_packCount_iff.mpr ⟨le_rfl,k⟩)
  · exact bot_le

theorem CountBound.bounded [IsFiniteMeasure B] (p : CountBound δ μ B) :
    ∀ᵐ u ∂μ, ∃ n, ¬Packed δ univ n u := by
  rw [ae_iff]
  let E := {u | ¬ ∃ n, ¬Packed δ univ n u}
  change μ E = 0
  by_contra h
  have b : (⨆ n : ℕ, (n : ℝ≥0∞) * μ E) ≤ B univ := by
    apply iSup_le
    intro n
    apply le_trans _ (p.tail MeasurableSet.univ n)
    apply mul_le_mul_right
    exact measure_mono fun u k => of_not_not fun z => k ⟨n,z⟩
  rw [← ENNReal.iSup_mul,ENNReal.iSup_natCast,ENNReal.top_mul h] at b
  exact (measure_ne_top B univ) (top_unique b)


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

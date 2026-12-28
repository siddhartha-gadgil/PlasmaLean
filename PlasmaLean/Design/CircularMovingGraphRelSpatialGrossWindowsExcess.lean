/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossWindowsFilm

/-! # Exact internal exchange of starts and stops -/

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
open scoped ContDiff ENNReal

namespace Gross.Windows
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks
open Cuts.PhaseMoment

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}

/-- Density of excess endpoints of either sign when a signed rate is
split before taking its positive and negative parts. -/
def excess (S : Finset Space) (a : Space → ℝ) :=
  ((∑ v ∈ S, |a v|) - |∑ v ∈ S, a v|)/2

theorem excess_nonneg (S : Finset Space) (a : Space → ℝ) : 0 ≤ excess S a :=
  div_nonneg (sub_nonneg.mpr (Finset.abs_sum_le_sum_abs a S)) zero_le_two

theorem excess_neg (S : Finset Space) (a : Space → ℝ) :
    excess S (fun v => -a v) = excess S a := by
  simp only [excess,abs_neg,Finset.sum_neg_distrib]

theorem split_positive (S : Finset Space) (a : Space → ℝ) :
    ∑ v ∈ S, ENNReal.ofReal (a v) =
      ENNReal.ofReal (∑ v ∈ S, a v) + ENNReal.ofReal (excess S a) := by
  have p (x : ℝ) : max x 0 = (|x| + x)/2 := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h,max_eq_left h]
      ring
    rw [abs_of_nonpos h,max_eq_right h]
    ring
  have q : ∑ v ∈ S, max (a v) 0 = max (∑ v ∈ S, a v) 0 + excess S a := by
    simp only [p,excess,← Finset.sum_div,Finset.sum_add_distrib]
    ring
  have b := congrArg ENNReal.ofReal q
  rw [ENNReal.ofReal_add (le_max_right _ _) (excess_nonneg S a),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_right _ _)] at b
  simpa only [ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left zero_le] using b

theorem packets (D : Set Space) (S : Finset Space) (F : Space → ℝ → Space → ℝ)
    (m : ∀ v ∈ S, Measurable (Function.uncurry (F v)))
    {H : ℝ → Space → ℝ} (e : ∀ t x, ∑ v ∈ S, F v t x = H t x) :
    ∑ v ∈ S, Clock.packet D (F v) 0 10 = Clock.packet D H 0 10 +
      Clock.packet D (fun t x => excess S (fun v => F v t x)) 0 10 := by
  have b : Measurable (fun z : ℝ × Space => H z.1 z.2) := by
    simp only [← e]
    exact Finset.measurable_sum _ (fun v hv => m v hv)
  ext U hu
  rw [sum_apply]
  unfold Clock.packet
  rw [← withDensity_add_left b.ennreal_ofReal]
  simp only [withDensity_apply _ hu]
  rw [← lintegral_finsetSum S
    (f:=fun v (z : ℝ × Space) => ENNReal.ofReal (F v z.1 z.2)) (fun v hv => (m v hv).ennreal_ofReal)]
  apply lintegral_congr_ae
  filter_upwards with z
  rw [Pi.add_apply,← e]
  exact split_positive S (fun v => F v z.1 z.2)

end Gross.Windows

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

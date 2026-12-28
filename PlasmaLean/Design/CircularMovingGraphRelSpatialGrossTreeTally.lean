/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeMerge

/-! # Real-valued integration against visit intensities -/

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

variable {α β : Measure Event}

def tally (f : Code → ℝ) (H : Stack) :=
  ∑ n ∈ Finset.range (Join.length H), f (entry H n)

theorem tally_meas {f : Code → ℝ} (m : Measurable f) : Measurable (tally f) := by
  have b : Measurable (fun p : Stack × ℕ => ∑ n ∈ Finset.range p.2, f (entry p.1 n)) :=
    measurable_from_prod_countable_left fun k =>
      Finset.measurable_sum (Finset.range k) (f:=fun n (H : Stack) => f (entry H n))
        (fun n _ => m.comp (entry_meas n))
  exact b.comp (measurable_id.prodMk length_meas)

theorem tally_pos {f : Code → ℝ} (j : Joined μ Splice.left Splice.right α β P)
    (m : Measurable f) (i : Integrable f μ) (p : ∀ z, 0 ≤ f z) :
    Integrable (tally f) P ∧ (∫ H, tally f H ∂P) = ∫ u, f u ∂μ := by
  have b (H : Stack) : 0 ≤ tally f H := Finset.sum_nonneg fun _ _ => p _
  have l : (∫⁻ H, ENNReal.ofReal (tally f H) ∂P) = ∫⁻ u, ENNReal.ofReal (f u) ∂μ := by
    rw [← j.observe m.ennreal_ofReal]
    exact lintegral_congr fun _ => ENNReal.ofReal_sum_of_nonneg (fun _ _ => p _)
  have k := tally_meas m
  constructor
  · apply (integrable_toReal_of_lintegral_ne_top k.ennreal_ofReal.aemeasurable
      (by rw [l,← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ p)]; exact ENNReal.ofReal_ne_top)).congr
    exact ae_of_all _ fun _ => ENNReal.toReal_ofReal (b _)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ b) k.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ p) m.aestronglyMeasurable,l]

theorem tally_eq {f : Code → ℝ} (j : Joined μ Splice.left Splice.right α β P)
    (m : Measurable f) (i : Integrable f μ) :
    Integrable (tally f) P ∧ (∫ H, tally f H ∂P) = ∫ u, f u ∂μ := by
  have a := i.pos_part
  have b : Integrable (fun z => max (-f z) 0) μ := i.neg.pos_part
  obtain ⟨u,h⟩ := tally_pos j (m.max measurable_const) a (fun _ => le_max_right _ _)
  obtain ⟨v,k⟩ := tally_pos (f:=fun z => max (-f z) 0) j (m.neg.max measurable_const) b (fun _ => le_max_right _ _)
  have e : f = fun x => max (f x) 0 - max (-f x) 0 := by
    ext x
    rcases le_total 0 (f x) with p|p
    · rw [max_eq_left p,max_eq_right (neg_nonpos.mpr p),sub_zero]
    rw [max_eq_right p,max_eq_left (neg_nonneg.mpr p),zero_sub,neg_neg]
  have t : tally f = fun H => tally (fun z => max (f z) 0) H -
      tally (fun z => max (-f z) 0) H := by
    ext H
    simp only [tally,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => congrFun e _
  rw [t]
  simp only
  rw [integral_sub u v,h,k,← integral_sub a b]
  exact ⟨u.sub' v,congrArg (fun g : Code → ℝ => ∫ z, g z ∂μ) e.symm⟩

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProducts

/-! # The measured weak equation admits every smooth time multiplier -/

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

namespace Kinetic

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}

theorem time_integral {f g : ℝ → ℝ} (a : ContDiff ℝ ∞ α)
    (k : IntervalIntegrable g volume r s)
    (m : ∀ t ∈ [[r,s]], f t - f r = ∫ u in r..t, g u) :
    α s * f s - α r * f r =
      ∫ t in r..s, deriv α t * f t + α t * g t := by
  let u := fun t => f r + ∫ v in r..t, g v
  have h : AbsolutelyContinuousOnInterval u r s :=
    (show ContDiffOn ℝ 1 (fun _ => f r) [[r,s]] from contDiffOn_const).absolutelyContinuousOnInterval.add
      (k.absolutelyContinuousOnInterval_intervalIntegral (c:=r) (by simp))
  have v : AbsolutelyContinuousOnInterval α r s :=
    (show ContDiff ℝ 1 α from a.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval
  have l (t : ℝ) (b : t ∈ [[r,s]]) : u t = f t := by
    rw [show u t = f r + ∫ v in r..t, g v from rfl,← m t b]
    abel
  have e := v.integral_deriv_mul_eq_sub h
  rw [l _ (by simp),l _ (by simp)] at e
  rw [← e]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [k.ae_hasDerivAt_integral] with t w b
  have j := uIoc_subset_uIcc b
  have d : HasDerivAt u (g t) t :=
    (w j r (by simp)).const_add (f r)
  rw [l _ j,d.deriv]

theorem weighted (p : KineticBalance D y i R) (a : ContDiff ℝ ∞ α)
    (f : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ)
    (j : r ∈ I) (k : s ∈ I) (l : r ≤ s) :
    α s * reward R i φ ψ s - α r * reward R i φ ψ r =
      ∫ t in r..s, deriv α t * reward R i φ ψ t + α t * rate R y i φ ψ t := by
  apply time_integral a (p.expected _ _ f g _ j _ k l).1
  intro t w
  exact (p.expected _ _ f g _ j _ (uIcc_subset_Icc j k w)
    ((uIcc_of_le l ▸ w : t ∈ Icc r s).1)).2

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

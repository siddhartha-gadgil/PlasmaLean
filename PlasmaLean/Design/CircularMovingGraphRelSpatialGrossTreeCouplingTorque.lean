/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeGeneratorExpected
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingBalance

/-! # Product rule for the measured angular generator -/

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


open Bath.AngleTest

def rotation (ψ : Space → ℝ) (p : Space) (j : Fin 3) := deriv (curve ψ j p) 0

theorem curve_at (ψ : Space → ℝ) (p : Space) (j : Fin 3) : curve ψ j p 0 = ψ p := by
  rw [curve,Function.comp_apply,show Bath.AngleTest.orbit j p 0 = p by
    ext l
    fin_cases j <;> fin_cases l <;> simp [Bath.AngleTest.orbit,Bath.turn] ]

theorem rotation_product {ψ ξ : Space → ℝ} (g : ContDiff ℝ ∞ ψ) (u : ContDiff ℝ ∞ ξ)
    (p : Space) (j : Fin 3) :
    rotation (ψ*ξ) p j = ψ p * rotation ξ p j + ξ p * rotation ψ p j := by
  have a := Bath.AngleTest.smooth (g.of_le (by simp)) j p
  have b := Bath.AngleTest.smooth (u.of_le (by simp)) j p
  change deriv (curve ψ j p * curve ξ j p) 0 = _
  rw [deriv_mul (a.differentiable (by simp) _) (b.differentiable (by simp) _),
    curve_at,curve_at]
  unfold rotation
  ring

theorem second_product {f g : ℝ → ℝ} (p : ContDiff ℝ 2 f) (q : ContDiff ℝ 2 g) (t : ℝ) :
    deriv (deriv (f*g)) t = f t * deriv (deriv g) t + g t * deriv (deriv f) t +
      2 * deriv f t * deriv g t := by
  have a := p.differentiable (by simp)
  have b := q.differentiable (by simp)
  have c := (show ContDiff ℝ 1 (deriv f) from p.deriv').differentiable (by simp)
  have d := (show ContDiff ℝ 1 (deriv g) from q.deriv').differentiable (by simp)
  have e : deriv (f*g) = deriv f * g + f * deriv g :=
    funext fun x => deriv_mul (a x) (b x)
  rw [e,deriv_add ((c t).mul (b t)) ((a t).mul (d t)),
    deriv_mul (c t) (b t),deriv_mul (a t) (d t)]
  ring

theorem lap_product {ψ ξ : Space → ℝ} (g : ContDiff ℝ ∞ ψ) (u : ContDiff ℝ ∞ ξ)
    (p : Space) :
    lap (ψ*ξ) p = ψ p * lap ξ p + ξ p * lap ψ p +
      2 * ∑ j, rotation ψ p j * rotation ξ p j := by
  unfold lap
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change deriv (deriv (curve ψ j p * curve ξ j p)) 0 = _
  rw [second_product (Bath.AngleTest.smooth (g.of_le (by simp)) j p)
    (Bath.AngleTest.smooth (u.of_le (by simp)) j p),curve_at,curve_at]
  unfold rotation
  ring

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

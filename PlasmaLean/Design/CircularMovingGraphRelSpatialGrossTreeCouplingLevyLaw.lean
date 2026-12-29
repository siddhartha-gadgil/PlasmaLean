/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProductRecord

/-! # Conditional moments for a scalar projection with constant covariance -/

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

open ProbabilityTheory
open scoped ProbabilityTheory

namespace Stochastic

variable {Ω Z : Type} {mΩ : MeasurableSpace Ω} {mZ : MeasurableSpace Z}
    {ℱ : Filtration I mΩ} {μ : Measure Ω} {v w s t : I}
    {X Y U V : I → Ω → ℝ} {f h : Ω → ℝ} {g k : Z → ℝ}
variable {ρ : TimeLaw μ Z} {E : Set Ω}
namespace Levy

variable {c : ℝ} {n j : ℕ} {a b : I}

/-- The hypotheses for the finite-horizon Lévy argument. All moments
are computed on a finite measure, which need not be a probability. -/
def Law (μ : Measure Ω) (ℱ : Filtration I mΩ) (X : I → Ω → ℝ) (c : ℝ) :=
  Covariation (labClock μ) ℱ X X (fun _ => c)

theorem Law.process (p : Law μ ℱ X c) : SquareMartingale ℱ μ X := p.left

variable [IsFiniteMeasure μ]

theorem Law.first (p : Law μ ℱ X c) (e : v ≤ w) (m : Multiplier ℱ μ v f) :
    (∫ z, f z * (X w z - X v z) ∂μ) = 0 := by
  simp only [mul_sub]
  apply Eq.trans (integral_sub (m.integrable (p.process.adapted.integrable w))
    (m.integrable (p.process.adapted.integrable v)))
  exact sub_eq_zero.mpr (p.process.weighted e m)

theorem Law.second (p : Law μ ℱ X c) (e : v ≤ w) (m : Multiplier ℱ μ v f) :
    (∫ z, f z * (X w z - X v z)^2 ∂μ) =
      (c * (w.val-v.val)) * ∫ z, f z ∂μ := by
  have h := Covariation.lab p e m
  simp only [sq]
  rw [h,← integral_const_mul]
  have d : (∫ _t in Ioc v.val w.val, c) = c * (w.val-v.val) := by
    simpa only [mul_one,lab_duration e] using (integral_const_mul
      (μ:=volume.restrict (Ioc v.val w.val)) c (fun _ => (1:ℝ)))
  apply integral_congr_ae
  rw [d]
  exact Eventually.of_forall fun _ => mul_comm _ _

theorem Law.energy (p : Law μ ℱ X c) (v : I) :
    (∫ z, X v z ^ 2 ∂μ) = c * v.val * μ.real univ := by
  have h := p.second (show clockZero ≤ v from v.property.1) (Multiplier.one ℱ μ clockZero)
  have e : (fun z => 1 * (X v z - X clockZero z)^2) =ᵐ[μ] fun z => X v z ^ 2 := by
    filter_upwards [p.process.initial] with z l
    simp [l]
  rw [← integral_congr_ae e]
  simpa [clockZero] using h

end Levy

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

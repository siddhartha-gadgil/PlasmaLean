/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLevyScale

/-! # Joint characteristic function of a centered Gaussian triple -/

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

/-- Product of three independent centered real Gaussians of variance
equal to the length of the time interval, including zero length. -/
def normal (_e : v ≤ w) : Measure Space :=
  (Measure.pi (fun _ : Fin 3 =>
    gaussianReal 0 (w.val-v.val).toNNReal)).map (WithLp.toLp 2)

instance normal_probability (e : v ≤ w) : IsProbabilityMeasure (normal e) := by
  unfold normal
  constructor
  rw [Measure.map_apply (WithLp.measurable_toLp 2 (Fin 3 → ℝ)) MeasurableSet.univ,
    preimage_univ,measure_univ]

theorem normal_transform (e : v ≤ w) (q : Space) :
    charFun (normal e) q = (↑(Real.exp (-(‖q‖^2 * (w.val-v.val))/2)):ℂ) := by
  unfold normal
  rw [charFun_pi]
  simp_rw [charFun_gaussianReal]
  rw [←Complex.exp_sum,Complex.ofReal_exp,EuclideanSpace.real_norm_sq_eq]
  congr 1
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr (show v.val ≤ w.val from e))]
  push_cast
  rw [Finset.sum_mul,←Finset.sum_neg_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem normal_event (e : v ≤ w) (q : Space) (μ : Measure Ω) (E : Set Ω) :
    charFun ((μ E) • normal e) q =
      (↑(Real.exp (-(‖q‖^2 * (w.val-v.val))/2)):ℂ) * (μ.real E:ℂ) := by
  rw [←normal_transform e q,charFun_apply,integral_smul_measure,charFun_apply,
    Complex.real_smul,mul_comm]
  rfl

end Levy

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

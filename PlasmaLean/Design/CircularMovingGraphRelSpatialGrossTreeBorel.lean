/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeIdentity

/-! # The full spacetime velocity law agrees on every Borel set -/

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

def neighborhood (d : 0 < δ) (A : Set (Event × Space)) : Probe where
  test z := thickenedIndicator d A z
  bound := 1
  scale := (δ.toNNReal⁻¹ : ℝ≥0)
  continuous := NNReal.continuous_coe.comp (thickenedIndicator d A).continuous
  b0 := zero_le_one
  l0 := NNReal.coe_nonneg _
  bounded z := by
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact NNReal.coe_le_coe.mpr (thickenedIndicator_le_one _ _ _)
  speed z v w := by
    have b := (lipschitzWith_thickenedIndicator d A).dist_le_mul (z,v) (z,w)
    rw [dist_prod_same_left,dist_eq_norm v w,NNReal.dist_eq] at b
    rw [Real.norm_eq_abs]
    exact b

theorem probe_ext {m n : Measure (Event × Space)} [IsFiniteMeasure m] [IsFiniteMeasure n]
    (e : ∀ F : Probe, (∫ z, F.test z ∂m) = ∫ z, F.test z ∂n) : m = n := by
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ => univ)
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed (by ext x; simp) (fun _ => isClosed_univ) (fun _ => measure_ne_top _ _) ?_
  intro A k
  have a := tendsto_integral_thickenedIndicator_of_isClosed m k stepSize_pos stepSize_limit
  have b := tendsto_integral_thickenedIndicator_of_isClosed n k stepSize_pos stepSize_limit
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact tendsto_nhds_unique a (b.congr' (Eventually.of_forall fun j =>
    (e (neighborhood (stepSize_pos j) A)).symm))

theorem Sequence.borel [L.NeBot] (p : Sequence a D y i h N L Q) :
    full Q = measuredVelocities D y i h := by
  let := finite_full (μ:=Q)
  let := (p.prepared 0).finite_phase
  have : IsFiniteMeasure (measuredVelocities D y i h) := by
    unfold measuredVelocities
    infer_instance
  exact probe_ext p.probe

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

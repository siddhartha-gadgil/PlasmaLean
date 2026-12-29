/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLevyGeometric

/-! # Lévy characterization by conditional scalar characteristic functions -/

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

variable [IsFiniteMeasure μ]

theorem Law.discrete (p : Law μ ℱ X c) (m : MeasurableSet[ℱ v] E) (e : v ≤ w)
    (b : ‖(step v w c n:ℂ)‖ ≤ 1) :
    ‖response μ X v w E - (step v w c n : ℂ)^(n+1) * (μ.real E:ℂ)‖ ≤
      ∫ z, ∑ j ∈ Finset.range (n+1), ‖err (jump X e n j z)‖ ∂μ := by
  let u (j : ℕ) := response μ X v (point e n j) E
  let d (j : ℕ) := ∫ z, ‖err (jump X e n j z)‖ ∂μ
  have h (j : ℕ) (l : j < n+1) : ‖u (j+1) - (step v w c n:ℂ)*u j‖ ≤ d j := by
    have r := p.response_step m (point_lo e n j) (point_mono e n (Nat.le_succ j))
    rw [point_step e l] at r
    exact r
  have a := geometric_bound b h
  unfold u at a
  rw [point_end,point_start,response_zero μ X v (ℱ.le _ _ m)] at a
  unfold jump
  rw [integral_finsetSum _ (fun j _ =>
    (p.err_integrable (point e n j) (point e n (j+1))).norm)]
  exact a

/-- Increments have the Gaussian conditional characteristic function
against every event observable in the full starting filtration. -/
theorem Law.characteristic (p : Law μ ℱ X c) (a : 0 ≤ c) (e : v ≤ w)
    (m : MeasurableSet[ℱ v] E) :
    (∫ z in E, osc (X w z - X v z) ∂μ) =
      (↑(Real.exp (-(c * (w.val-v.val))/2)):ℂ) * (μ.real E:ℂ) := by
  have d := (step_limit v w c).mul_const (μ.real E:ℂ)
  have h : Tendsto (fun n => (step v w c n:ℂ)^(n+1) * (μ.real E:ℂ)) atTop
      (𝓝 (response μ X v w E)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (p.errors_vanish a e)
    filter_upwards [step_small e a] with n k
    rw [dist_comm,dist_eq_norm]
    exact p.discrete m e k
  rw [←integral_indicator (ℱ.le _ _ m)]
  exact tendsto_nhds_unique h d

end Levy

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

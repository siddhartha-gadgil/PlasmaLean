/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLevyLaw

/-! # Square estimates with unbounded predictable multipliers -/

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

def weightedChange (f : Ω → ℝ) (X : I → Ω → ℝ) (v w : I) (z : Ω) :=
  f z * (X w z - X v z)

theorem Law.square_weighted (p : Law μ ℱ X c) (a : 0 ≤ c) (e : v ≤ w)
    (d : StronglyMeasurable[ℱ v] f) (b : MemLp f 2 μ) :
    MemLp (weightedChange f X v w) 2 μ ∧
    (∫ z, weightedChange f X v w z ^ 2 ∂μ) ≤
      c * (w.val-v.val) * ∫ z, f z ^ 2 ∂μ := by
  let g (n : ℕ) (z : Ω) := min (n:ℝ) (f z ^ 2)
  have m (n : ℕ) : Multiplier ℱ μ v (g n) := by
    refine ⟨(measurable_const.min (d.measurable.pow_const 2)).stronglyMeasurable,n,?_⟩
    exact Eventually.of_forall fun z => by
      unfold g
      rw [Real.norm_of_nonneg (by positivity)]
      exact min_le_left ..
  let F (n : ℕ) (z : Ω) := g n z * (X w z - X v z)^2
  have u (n : ℕ) : Integrable (F n) μ :=
    (m n).integrable (p.process.change_two v w).integrable_sq
  have q (n : ℕ) : 0 ≤ᵐ[μ] F n :=
    Eventually.of_forall fun z => mul_nonneg (le_min (by positivity) (sq_nonneg _)) (sq_nonneg _)
  have l : ∀ᵐ z ∂μ, Tendsto (fun n => F n z) atTop
      (𝓝 (weightedChange f X v w z ^ 2)) := by
    refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f z^2))]
      with n k
    unfold F g weightedChange
    rw [min_eq_right k,mul_pow]
  have k (n : ℕ) : (∫ z, F n z ∂μ) ≤ c * (w.val-v.val) * ∫ z, f z ^ 2 ∂μ := by
    apply (p.second e (m n)).trans_le
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg a (sub_nonneg.mpr e))
    exact integral_mono (MemLp.of_bound (p:=1) (m n).meas.aestronglyMeasurable _
      (m n).bound.choose_spec |>.integrable le_rfl) b.integrable_sq fun _ => min_le_right ..
  have t := Eventually.of_forall (f:=atTop) u
  have r := Eventually.of_forall (f:=atTop) q
  have s := (Eventually.of_forall (f:=atTop) k).frequently
  have o := b.aestronglyMeasurable.mul (p.process.change_two v w).aestronglyMeasurable
  exact ⟨(memLp_two_iff_integrable_sq o).mpr (TauCeti.integrable_of_tendsto_of_integral_le t r l s),
    TauCeti.integral_le_of_tendsto_of_integral_le t r l s⟩

end Levy

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

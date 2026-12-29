/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftFatou

/-! # Pairing a mean-square limit with a fixed L² random variable -/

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

theorem inner_pair (a : MemLp f 2 μ) (b : MemLp h 2 μ) :
    ⟪a.toLp f,b.toLp h⟫ = ∫ z, f z * h z ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a.coeFn_toLp,b.coeFn_toLp] with z p q
  rw [p,q,Real.inner_apply]

theorem distance_square (a : MemLp f 2 μ) (b : MemLp h 2 μ) :
    dist (a.toLp f) (b.toLp h) ^ 2 = ∫ z, (f z - h z)^2 ∂μ := by
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (a.toLp f) (b.toLp h),a.coeFn_toLp,b.coeFn_toLp] with z h l k
  rw [h,Pi.sub_apply,l,k,Real.inner_apply,sq]

variable {A : ℕ → I → Ω → ℝ}

/-- Convergence at each observation time in the actual Hilbert space
of square-integrable random variables. -/
structure MeanLimit (μ : Measure Ω) (A : ℕ → I → Ω → ℝ) (X : I → Ω → ℝ) : Prop where
  square : ∀ v, MemLp (X v) 2 μ
  limit : ∀ v, ∀ h : ∀ n, MemLp (A n v) 2 μ,
    Tendsto (fun n => (h n).toLp (A n v)) atTop (𝓝 ((square v).toLp (X v)))

theorem MeanLimit.pair (l : MeanLimit μ A X)
    (p : ∀ n, SquareMartingale ℱ μ (A n)) (a : MemLp f 2 μ) (v : I) :
    Tendsto (fun n => ∫ z, A n v z * f z ∂μ) atTop (𝓝 (∫ z, X v z * f z ∂μ)) := by
  have d := (l.limit v (fun n => (p n).square v)).inner (𝕜:=ℝ)
    (tendsto_const_nhds (x:=a.toLp f))
  simpa only [inner_pair] using d

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingReconstructBound

/-! # The square-integrable extension of the row stochastic integral -/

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
variable {T : Fin 3 → I → Ω → ℝ} {σ H : Fin 3 → Z → ℝ}
    {π : Fin 3 → Fin 3 → Z → ℝ}

/-- Stochastic integral against a three-coordinate driver obtained by
mean-square completion of the bounded predictable integrals. It records
both the coefficient convergence on the time law and the path limits. -/
structure SquareRow (ρ : TimeLaw μ Z) (ℱ : Filtration I mΩ)
    (T : Fin 3 → I → Ω → ℝ) (σ : Fin 3 → Z → ℝ) (X : I → Ω → ℝ) : Prop where
  martingale : SquareMartingale ℱ μ X
  coefficients : ∀ j, MemLp (σ j) 2 ρ.law
  completion : ∃ (H : ℕ → Fin 3 → Z → ℝ) (A : ℕ → I → Ω → ℝ),
    (∀ n, Row ρ ℱ T (H n) (A n)) ∧
    (∀ n, Integrable (rowDifference (H n) σ) ρ.law) ∧
    Tendsto (fun n => ∫ z, rowDifference (H n) σ z ∂ρ.law) atTop (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ v : I, (∫ z, (A n v z - X v z)^2 ∂μ) < ε) ∧
    (∀ ε : ℝ≥0, 0 < ε →
      Tendsto (fun n => μ {z | ∃ v, (ε:ℝ) < dist (A n v z) (X v z)}) atTop (𝓝 0))

theorem MatrixLaw.integral [IsFiniteMeasure μ] (p : MatrixLaw ρ ℱ X T σ π)
    {F : ℕ → Fin 3 → Z → ℝ} {A : ℕ → I → Ω → ℝ}
    (a : ∀ n, Row ρ ℱ T (F n) (A n)) (h : ∀ n, FixedRow ρ π (F n))
    (b : ∀ j, MemLp (σ j) 2 ρ.law)
    (d : Tendsto (fun n => ∫ z, rowDifference (F n) σ z ∂ρ.law) atTop (𝓝 0)) :
    SquareRow ρ ℱ T σ X := by
  refine ⟨p.variance.left,b,F,A,a,fun n => (p.error (a n) (h n)).integrable,d,?_,?_⟩
  · intro ε e
    filter_upwards [d.eventually (gt_mem_nhds e)] with n c v
    exact (p.error_time (a n) (h n) v).trans_lt c
  intro ε e
  have u : ((ε^2:ℝ≥0) : ℝ≥0∞) ≠ 0 := by positivity
  have g := ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal d) (.inr u)
  rw [ENNReal.ofReal_zero,ENNReal.zero_div] at g
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g
    (fun _ => bot_le) fun n => p.error_path (a n) (h n) e

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingReconstructFixed

/-! # Dominated approximation for singular coefficients -/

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

theorem MatrixLaw.recover [IsFiniteMeasure μ] (p : MatrixLaw ρ ℱ X T σ π)
    {F : ℕ → Fin 3 → Z → ℝ}
    (a : ∀ n, ∃ A, Row ρ ℱ T (F n) A) (h : ∀ n, FixedRow ρ π (F n))
    (b : ∀ j, MemLp (σ j) 2 ρ.law)
    (d : ∀ n j z, ‖F n j z - σ j z‖ ≤ ‖σ j z‖)
    (l : ∀ j z, ∀ᶠ n in atTop, F n j z = σ j z) :
    SquareRow ρ ℱ T σ X := by
  choose A k using a
  apply p.integral k h b
  have m (n : ℕ) := (p.error (k n) (h n)).integrable.aestronglyMeasurable
  have v (n : ℕ) : ∀ᵐ z ∂ρ.law, ‖rowDifference (F n) σ z‖ ≤ rowEnergy σ z := by
    refine Eventually.of_forall fun z => ?_
    have e : 0 ≤ rowDifference (F n) σ z := by
      unfold rowDifference rowEnergy
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_of_nonneg e]
    unfold rowDifference rowEnergy
    apply Finset.sum_le_sum
    intro j _
    simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (d n j z) 2
  have c : ∀ᵐ z ∂ρ.law, Tendsto (fun n => rowDifference (F n) σ z) atTop (𝓝 0) := by
    refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_all.mpr (fun j => l j z))] with n e
    simp only [rowDifference,rowEnergy,Pi.sub_apply,e,sub_self]
    simp
  simpa using tendsto_integral_of_dominated_convergence (rowEnergy σ)
    (f:=fun _ => 0) m p.variance.integrable v c

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

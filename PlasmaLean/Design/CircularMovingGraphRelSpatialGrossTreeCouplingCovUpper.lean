/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingCovScale
public import TauCeti.MeasureTheory.Integral.Bochner.Fatou
public import TauCeti.Probability.Martingale.Basic

/-! # The sharp integrated variance bound and square integrability of every martingale -/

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

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ} {z : Book} {v w : I}
variable {u' : Transition.Jet State} {V : Set Book}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- Fatou's lemma removes the rescaled penalty, controlling the
actual second moment by the integrated quadratic form of the generator. -/
theorem variance_upper (j : u ∈ tests y i) :
    MemLp (change u last) 2 P ∧
      (∫ z, change u last z ^ 2 ∂P) ≤ ∫ z, rateCov y i u u z.2 ∂Q := by
  have h : ∀ᶠ n in atTop, Integrable (boundedSquare u n) P :=
    Eventually.of_forall fun n => (p.bounded_integral j n).1
  have k : ∀ᶠ n in atTop, 0 ≤ᵐ[P] boundedSquare u n := by
    filter_upwards with n
    exact ae_of_all _ fun _ => mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (penalty_nonneg _)
  have e : ∃ᶠ n in atTop, (∫ z, boundedSquare u n z ∂P) ≤ ∫ z, rateCov y i u u z.2 ∂Q :=
    (Eventually.of_forall fun n => (p.bounded_integral j n).2).frequently
  have l : ∀ᵐ z ∂P,
      Tendsto (fun n => boundedSquare u n z) atTop (𝓝 (change u last z ^ 2)) :=
    ae_of_all _ (square_limit u)
  rw [memLp_two_iff_integrable_sq (p.change_meas j last).aestronglyMeasurable]
  exact ⟨TauCeti.integrable_of_tendsto_of_integral_le h k l e,
    TauCeti.integral_le_of_tendsto_of_integral_le h k l e⟩

theorem corrected_two (j : u ∈ tests y i) (a : Stamp) : MemLp (corrected u a) 2 P := by
  have := p.finite
  apply (p.martingale j).memLp_of_le (le_last a) one_le_two
  obtain ⟨C,k⟩ := (compact p.regular y i 0 10).exists_bound_of_continuousOn
    (p.regularity j).1.continuousOn
  have b : MemLp (corrected u first) 2 P := by
    apply MemLp.of_bound (p.corrected_int j first).aestronglyMeasurable C
    filter_upwards [p.inside] with z h
    simpa [corrected,accrual,along] using k _ (h first)
  have e : change u last + corrected u first = corrected u last := by
    ext z
    simp [change]
  rw [← e]
  exact (p.variance_upper j).1.add b

/-- Conditional orthogonality at a pair of observation times. -/
theorem variance_step (j : u ∈ tests y i) (h : a ≤ b) (m : MeasurableSet[observed a] V) :
    (∫ z in V, (corrected u b z - corrected u a z)^2 ∂P) =
      (∫ z in V, corrected u b z ^ 2 ∂P) - ∫ z in V, corrected u a z ^ 2 ∂P := by
  rw [(p.martingale j).setIntegral_sub_sq h (p.corrected_two j _) m,
    integral_sub (p.corrected_two j b).integrable_sq.integrableOn
      (p.corrected_two j a).integrable_sq.integrableOn]

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

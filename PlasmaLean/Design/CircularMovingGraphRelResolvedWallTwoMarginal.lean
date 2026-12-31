/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTwoCosts

/-! # Absorb the occupation charge in the stopped bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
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
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

namespace Process

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
  {χ : Space → ℝ} {g : State → ℝ} {u : Transition.Jet State} {A : ℝ}

open Matched.Resolved

variable {E : Measure Book} {B C F K : ℝ} {ψ : Space → ℝ}

variable {κ R : ℝ}

/-- At any fixed time the stopped law splits into active and passive
records. The passive term will cancel the leading entry charge for
electrons. -/
theorem Charged.split (b : Charged D y i P χ κ R) (d : Regular D)
    (c : Continuous χ) (t : ℝ) (l : t ∈ I) :
    (∫ z, χ z.2.1 ∂sample D y i t) + (∫ z, χ z.2.1 ∂passive D y i t t) ≤
      charge D y i χ κ R := by
  have := snapshot_finite d y i t
  have g : Continuous (fun z : State => χ z.2.1) := c.comp (continuous_fst.comp continuous_snd)
  have j := compact_int (compact d y i 0 10) (snapshot_inside d y i l) g
  have u := b.marginal t l
  rw [Kinetic.snapshot] at j u
  obtain ⟨l₁, l₂⟩ := integrable_add_measure.mp j
  rwa [integral_add_measure l₁ l₂] at u

/-- The factor 1/40 in the definition of the charge allows the
occupation term to be absorbed over ten seconds. -/
theorem Charged.cost (b : Charged D y i P χ κ R) (d : Regular D)
    (c : Continuous χ) (n : ∀ x, 0 ≤ χ x) :
    charge D y i χ κ R ≤
      2 * ((1 + κ) * (∫ z, χ z.2.1 ∂incoming D y i 0 10) + R) := by
  have h (t : ℝ) (l : t ∈ I) :
      (∫ z, χ z.2.1 ∂sample D y i t) ≤ charge D y i χ κ R :=
    (le_add_of_nonneg_right (integral_nonneg fun _ => n _)).trans (b.split d c t l)
  have a := occupation_bound d y i c h
  have p : 0 ≤ ∫ z, χ z.2.1 ∂occupied D y i 0 10 :=
    integral_nonneg fun _ => n _
  unfold charge at a ⊢
  linarith only [a, p]

/-- The relative entry error can be chosen after the reaction law
but before any scattering rates. -/
def slack (K : ℝ) := 1 / (40 * (1 + K))

theorem slack_bounds (k : 0 ≤ K) :
    0 < slack K ∧ slack K ≤ 1 ∧ slack K * K ≤ 1 / 40 := by
  have j : 0 < 40 * (1 + K) := by positivity
  unfold slack
  refine ⟨by positivity, (div_le_iff₀ j).2 (by linarith), ?_⟩
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ j).2 (by linarith)

end Process

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

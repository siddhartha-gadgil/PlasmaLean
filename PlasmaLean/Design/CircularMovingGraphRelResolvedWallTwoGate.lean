/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTwoMarginal

/-! # Absorb the electron replacement error at the same barrier -/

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

variable {R Rₑ : ℝ}

/-- Local replacement cancels the leading charge, leaving two small
fractions of the electron occupation and an absolute remainder. -/
theorem Charged.electrons (a : Charged D y 2 E χ (slack K) Rₑ) (d : Regular D)
    (c : Continuous χ) (n : ∀ x, 0 ≤ χ x) (k : 0 ≤ K)
    (birth : WallBirth.Inheritance y K) (bal : WallBirth.Balance y)
    (zero : (∫ z, χ z.2.1 ∂sample D y 2 0) = 0) :
    (∫ z, χ z.2.1 ∂occupied D y 2 0 10) ≤ 20 * Rₑ := by
  have j := gate d c c n (fun _ => le_rfl) k birth 2
  rw [zero, zero_add] at j
  obtain ⟨p, _, b⟩ := slack_bounds k
  have u := (mul_le_mul_of_nonneg_left j p.le).trans
    (le_trans (mul_assoc _ _ _).ge
      (mul_le_mul_of_nonneg_right b (integral_nonneg fun _ => n _)))
  have m (t : ℝ) (l : t ∈ I) : (∫ z, χ z.2.1 ∂sample D y 2 t) ≤
      (∫ z, χ z.2.1 ∂occupied D y 2 0 10) / 20 + Rₑ := by
    have h := a.split d c t l
    have e := cancel d c bal t l
    rw [zero, zero_add] at e
    unfold charge at h
    linarith only [h, u, e]
  linarith only [occupation_bound d y 2 c m]

/-- One common nonnegative barrier suffices for both species. -/
theorem Charged.transfer (a : Charged D y 2 E χ (slack K) Rₑ)
    (b : Charged D y i P χ (slack K) R) (d : Regular D)
    (c : Continuous χ) (n : ∀ x, 0 ≤ χ x) (k : 0 ≤ K)
    (birth : WallBirth.Inheritance y K) (bal : WallBirth.Balance y)
    (ze : (∫ z, χ z.2.1 ∂sample D y 2 0) = 0)
    (zi : (∫ z, χ z.2.1 ∂sample D y i 0) = 0) (w : ∀ x ∈ U, 1 ≤ χ x) :
    P.real {z | ∃ t ∈ I, particlePosition z t ∈ U} ≤ 2 * R + 80 * K * Rₑ := by
  have j := gate d c c n (fun _ => le_rfl) k birth i
  rw [zi, zero_add] at j
  have u := j.trans (mul_le_mul_of_nonneg_left (a.electrons d c n k birth bal ze) k)
  have p := mul_le_mul_of_nonneg_right (slack_bounds k).2.1
    (show 0 ≤ ∫ z, χ z.2.1 ∂incoming D y i 0 10 from integral_nonneg fun _ => n _)
  exact (b.stopped U w).trans ((b.cost d c n).trans (by linarith only [p, u]))

end Process

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

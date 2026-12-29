/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteMaxwellProbe

/-! # Spacetime covariance of Maxwell evolution in a measured vessel -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace DiluteMaxwell

open Bath.Burn.Rel.Einstein Grey

open Fields.QSRank Discrepancy.Rays.Maxwell
open scoped Interval

variable {W : Set Space} {a Λ k : ℝ} {F G J X Y R : Field}

/-- The same covariance statement covers both curl equations.
The signed action distinguishes the time, space and source factors. -/
theorem covariance (ha : 0 < a) (m : Evolves (Dilation.back Λ ⁻¹' W) 10 F G J)
    (h : ∀ u ∈ Icc (0:ℝ) 10, ∀ᵐ z, z ∈ Dilation.back Λ ⁻¹' W →
      X (a^2*u) (span a • z) = k • F u z ∧
      Y (a^2*u) (span a • z) = (k*SI.light) • G u z ∧
      R (a^2*u) (span a • z) = (k/a^2) • J u z) :
    Evolves (vessel a Λ W) (a^2*10) X Y R := by
  have segment (u : ℝ) (hu : u ∈ Icc (0:ℝ) 10) (A : ℝ × Space → Space)
      (p : Probe (vessel a Λ W) A) :
      (∫ z, ⟪X (a^2*u) z,A (a^2*u,z)⟫) - (∫ z, ⟪X 0 z,A (0,z)⟫) =
        ∫ v in Ioc 0 (a^2*u), ∫ z,
          Actual.action A v z (X v z) (Y v z) (R v z) := by
    have face (t) (ht : t ∈ Icc (0:ℝ) 10) := p.face (F := F) (X := X) (u := t) (k := k) ha
      ((h t ht).mono (fun _ e hz => (e hz).1))
    have f := face 0 (by norm_num)
    rw [mul_zero] at f
    rw [face u hu,f,← mul_sub,← mul_sub,m u hu _ (p.scale ha),clock ha hu.1]
    let Y₀ := fun v => ∫ z, Actual.action (pull a A) v z (F v z) (G v z) (J v z)
    have eq : (∫ v in Ioc 0 u, ∫ z, Actual.action A (a^2*v) z (X (a^2*v) z) (Y (a^2*v) z)
        (R (a^2*v) z)) =
        ∫ v in Ioc 0 u, (span a)^3 * ((k/a^2) * Y₀ v) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact p.response (u := v) ha (h v ⟨hv.1.le,hv.2.trans hu.2⟩)
    rw [eq,integral_const_mul,integral_const_mul]
    change (span a)^3 * (k * ∫ v in Ioc 0 u, Y₀ v) = _
    field_simp
  intro t ht A p
  have e := segment _ (backward ha ht) A p
  rw [mul_div_cancel₀ _ (show a^2 ≠ 0 by positivity)] at e
  exact e

end DiluteMaxwell
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

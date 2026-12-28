/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialPhotonCostLaunch

/-! # A measurable photon preload and its SI energy on any cut -/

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

namespace PhotonCost
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup

variable {τ b Λ : ℝ} {d : Device τ b} {D S : Set Space} {q : Space → ℝ}

theorem kev_pos : 0 < Fusion.keV := by norm_num [Fusion.keV]

/-- The profile q is in keV per initial core electron on S.
Values outside S are ignored. -/
structure Preload (d : Device τ b) (Λ : ℝ) (S : Set Space) (q : Space → ℝ) : Prop where
  region : MeasurableSet S
  inside : S ⊆ inner d Λ
  measurable : Measurable q
  limits : ∀ z ∈ S, q z ∈ Icc (0:ℝ) 0.1

/-- A profile on the actual protected magnetic tube is admissible. -/
theorem tube_preload {r : ℝ} (tube : Conduction.MagneticTube d r Λ)
    (m : Measurable q) (b : ∀ z ∈ Conduction.axisTube r Λ, q z ∈ Icc (0:ℝ) 0.1) :
    Preload d Λ (Conduction.axisTube r Λ) q :=
  ⟨tube.op.measurableSet,fun _ hz => (tube.quiet hz).1,m,b⟩

/-- Absorbed energy density in joules per cubic metre. -/
def photonDensity (S : Set Space) (q : Space → ℝ) (z : Space) :=
  (10^20 * Fusion.keV) * S.indicator q z

/-- The debit is a single launch cost in joules, measured on D. -/
def debit (S : Set Space) (q : Space → ℝ) (D : Set Space) :=
  ∫ z in D, photonDensity S q z

theorem Preload.density_bounds (a : Preload d Λ S q) (z : Space) :
    photonDensity S q z ∈ Icc 0 (10^20 * Fusion.keV * 0.1) := by
  have h : S.indicator q z ∈ Icc (0:ℝ) 0.1 := by
    by_cases e : z ∈ S
    · rw [indicator_of_mem e]; exact a.limits z e
    rw [indicator_of_notMem e]
    norm_num
  have p := kev_pos
  exact ⟨mul_nonneg (by positivity) h.1,mul_le_mul_of_nonneg_left h.2 (by positivity)⟩

theorem Preload.integrable (a : Preload d Λ S q) (finite : volume D ≠ ⊤) :
    IntegrableOn (photonDensity S q) D := by
  have m : Measurable (photonDensity S q) :=
    measurable_const.mul (a.measurable.indicator a.region)
  refine (integrableOn_const (C:=10^20 * Fusion.keV * 0.1) finite).mono'
    m.aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (a.density_bounds z).1]
  exact (a.density_bounds z).2

theorem Preload.debit_eq (a : Preload d Λ S q) (D : Set Space) :
    debit S q D = 10^20 * Fusion.keV * ∫ z in D ∩ S, q z := by
  unfold debit photonDensity
  rw [integral_const_mul,setIntegral_indicator a.region]

theorem Preload.total (a : Preload d Λ S q) (sub : S ⊆ D) :
    debit S q D = 10^20 * Fusion.keV * ∫ z in S, q z := by
  rw [a.debit_eq,inter_eq_self_of_subset_right sub]

theorem Preload.debit_nonneg (a : Preload d Λ S q) (D : Set Space) : 0 ≤ debit S q D :=
  integral_nonneg fun z => (a.density_bounds z).1

end PhotonCost
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathCaps

/-! # Eulerian field caps give instantaneous bounds on almost every trajectory -/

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

/-- Field ceiling in V/m converted to a species-specific bound in
units of (keV/c)/s. -/
def accelerationCap (i : Fin 4) (E : ℝ) := ‖SI.light/Fusion.keV * SI.charge i‖ * E

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- An exceptional set of spatial points at every fixed time is
harmless for almost every trajectory and almost every lived time. -/
theorem along_ae {A : Set State} (m : MeasurableSet A)
    (h : ∀ᵐ u ∂occupied D y i 0 10, u ∈ A) :
    ∀ᵐ z ∂P, ∀ᵐ t ∂volume.restrict (lived z), (t,(travel z t).2) ∈ A := by
  have := p.finite
  obtain ⟨J,hJ,_,d⟩ := p.disintegrate
  rw [← p.joint,← d] at h
  have k := (ae_map_iff measurable_snd.aemeasurable m).mp h
  filter_upwards [p.correct_time d,p.representation d,Measure.ae_ae_of_ae_compProd k] with z a b c
  change ∀ᵐ u ∂J z, u ∈ A at c
  rw [b] at c
  have v := (ae_map_iff (travel_meas z).aemeasurable m).mp c
  filter_upwards [a,v] with t e l
  rw [show (t,(travel z t).2) = travel z t from Prod.ext e.symm rfl]
  exact l

/-- The smaller estimate in terms of the actual electric field is
independent of any magnetic ceiling and of the scattering frequency. -/
theorem electric_caps {E : ℝ}
    (e : ∀ t ∈ I, ∀ᵐ x ∂volume.restrict D, ‖y.E t x‖ ≤ E) :
    ∀ᵐ z ∂P, Bounds y i z (accelerationCap i E) := by
  let A := {u : State | ‖electricForce y i u.1 u.2.1‖ ≤ accelerationCap i E}
  have m : MeasurableSet A := measurableSet_le (electricForce_meas y i).norm measurable_const
  have k : ∀ᵐ u ∂occupied D y i 0 10, u ∈ A := by
    have := phase_finite p.regular y i
    apply (withDensity_absolutelyContinuous _ _).ae_le
    apply (Measure.ae_prod_iff_ae_ae m).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    have r : MeasurableSet {q : PairSpace | (t,q) ∈ A} := measurable_prodMk_left m
    apply (Measure.ae_prod_iff_ae_ae r).mpr
    filter_upwards [e t (Ioc_subset_Icc_self h)] with x v
    filter_upwards with q
    change ‖electricForce y i t x‖ ≤ accelerationCap i E
    rw [electricForce,norm_smul]
    exact mul_le_mul_of_nonneg_left v (norm_nonneg _)
  filter_upwards [p.motion,p.magnitude,p.along_ae m k] with z h v u
  exact bounds_of_electric h v u

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

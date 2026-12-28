/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPopulationInventory
public import PlasmaLean.Design.CircularMovingGraphRelPerturbDiagnostics

/-! # A common distribution bound for the finite-pulse device -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic



variable {P : Parameters} {P₀ R N Q L C Λ tol : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {W : Set Space}
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

variable {H' : Space → Space} {P' : Parameters} {P₀' R' N' Q' L' C' alt ε' : ℝ}
    {s' : Sensors} {rate' : Fin 6 → ℝ → ℝ} {W' : Set Space}
variable (u : MeteredRun v H' x y ε' P' P₀' R' N' Q' L' s' rate' W' C' Λ alt)

/-- L¹ difference of all six densities as a fraction of the actual
particle count. The conversion to particles per cubic metre cancels
between numerator and denominator. -/
def fractionGap (t : ℝ) :=
  (∫ z, ‖r.phase t z - u.phase t z‖) / particlesAt r t

theorem compare_relative (sg : Sample.Singular L rate) (sg' : Sample.Singular L' rate')
    (pl : 0 < Λ) (inner : (core v.R v.z).Nonempty)
    {M : ℝ} (m : CollarBound v M Λ) {t : ℝ} (ht : t ∈ Icc 0 10) :
    0 < particlesAt r t ∧ particlesAt r t = particlesAt u t ∧
    fractionGap r u t ≤ (4*M/referenceCount v) / (SI.light*Λ) := by
  have p := mul_pos light_pos pl
  have q := reference_pos inner
  rw [fractionGap,population_exact r sg pl ht,population_exact u sg' pl ht]
  refine ⟨mul_pos (pow_pos p 3) q,rfl,?_⟩
  apply le_trans (div_le_div_of_nonneg_right
    ((population_pair r u sg sg' pl ht).trans (mul_le_mul_of_nonneg_left m (by norm_num)))
    (mul_nonneg (pow_nonneg p.le _) q.le))
  apply le_of_eq
  field_simp

/-- One constant for any two metered pulses on the same dilated zones.
The kinetic cutoffs and scattering coefficients may vary with scale. -/
def UniformPopulation (v : TraceVacuum l j A₀ B₀ D₀ E₀) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ Λ : ℝ in atTop, 0 < Λ ∧
    ∀ {a : Rel.Kernel.Preparation} {c : ℝ} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
      {H H' : Space → Space} {P P' : Parameters} {s s' : Sensors} {W W' : Set Space}
      {ε P₀ R N Q L C tol ε' P₀' R' N' Q' L' C' alt : ℝ} {rate rate' : Fin 6 → ℝ → ℝ}
      (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
      (u : MeteredRun v H' x y ε' P' P₀' R' N' Q' L' s' rate' W' C' Λ alt),
      Sample.Singular L rate → Sample.Singular L' rate' → ∀ t ∈ Icc (0:ℝ) 10,
        0 < particlesAt r t ∧ particlesAt r t = particlesAt u t ∧
        fractionGap r u t ≤ K / (SI.light*Λ)

theorem uniform_population (inner : (core v.R v.z).Nonempty) : UniformPopulation v := by
  obtain ⟨M,p,m⟩ := collar_eventually v
  refine ⟨4*M/referenceCount v,div_pos (by positivity) (reference_pos inner),?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),m] with Λ pl h
  refine ⟨pl,?_⟩
  intro a c x y H H' P P' s s' W W' ε P₀ R N Q L C tol ε' P₀' R' N' Q' L' C' alt
    rate rate' r u sg sg' t ht
  exact compare_relative r u sg sg' pl inner h ht

end Conduction

/-- The same reference winding admits arbitrarily accurate agreement
in six-species number across the entire measured family. -/
theorem ten_second_population (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ d : Device τ b, d.TenSeconds ∧ d.RobustBurn ∧ d.Scenarios ∧
      Conduction.UniformPopulation d.v := by
  obtain ⟨d,h,r,g⟩ := ten_second_scenarios τ b pt pb
  exact ⟨d,h,r,g,Conduction.uniform_population ⟨_,d.wall.pressure.2.1⟩⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

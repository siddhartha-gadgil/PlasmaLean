/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariablePhase

/-! # A global spacetime envelope for the full measured occupation law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Tree.Kinetic

open Rel.Kernel.Local.Reaction Rel.Transfer
open MeteredRun Conduction Planar.Kinetic
namespace Orbit.Magnetic
open Occupation.Variable
variable {B : Space → Space} {k : Collar B} {R : Measure Book}
    {K C P V σ ρ η ζ ξ Θ H : ℝ} {i : Fin 4} {D U : Set Space} {r : Measurement d}

open Gross.Tree.Kinetic.Joint

theorem slice_ceiling (r : Measurement d) (D : Set Space) (m : MeasurableSet A)
    (i : Fin 4) {G : Space → ℝ≥0∞} (f : Measurable G) (t : ℝ) :
    (∫⁻ s, Occupation.read A G s ∂Gross.Tree.Kinetic.sample D r.system i t) ≤
      volume (A ∩ D) * ∫⁻ p, G p ∂ceilingLaw (b.P.A+10*b.N) L := by
  rw [Crossing.snapshot _ _ _ _ (Occupation.read_meas m f),
    mul_comm (volume (A ∩ D)),← Measure.restrict_apply m,← lintegral_indicator_const m]
  apply lintegral_mono
  intro x
  by_cases j : x ∈ A
  · simp only [Occupation.read,indicator_of_mem j]
    exact lintegral_mono' (density_law r i t x) le_rfl
  simp [Occupation.read,j]

theorem sweep (r : Measurement d) (reg : Cuts.Regular D) (m : MeasurableSet A)
    (i : Fin 4) {G : Space → ℝ≥0∞} (f : Measurable G) :
    (∫⁻ s, Occupation.read A G s ∂occupied D r.system i 0 10) ≤
      volume (A ∩ D) * (10 * ∫⁻ p, G p ∂ceilingLaw (b.P.A+10*b.N) L) := by
  rw [Gross.Tree.Kinetic.Joint.Renewal.full_occupation reg _ _ (Occupation.read_meas m f)]
  refine (lintegral_mono (slice_ceiling r D m i f)).trans_eq ?_
  rw [setLIntegral_const,Real.volume_Ioc]
  norm_num
  rw [mul_assoc,mul_comm _ (10:ℝ≥0∞)]

theorem actual_cap (r : Measurement d) (reg : Cuts.Regular D) (i : Fin 4) :
    ∀ᵐ s ∂occupied D r.system i 0 10, ‖s.2.2‖ ≤ L := by
  let K := closedBall (0:Space) L
  let G := Kᶜ.indicator (1 : Space → ℝ≥0∞)
  have m : MeasurableSet Kᶜ := measurableSet_closedBall.compl
  have f : Measurable G := measurable_const.indicator m
  have z := sweep r reg MeasurableSet.univ i f
  have n : (∫⁻ p, G p ∂ceilingLaw (b.P.A+10*b.N) L) = 0 := by
    rw [ceilingLaw,lintegral_smul_measure]
    simp [G,lintegral_indicator_one m,Measure.restrict_apply m,K]
  rw [n,mul_zero,mul_zero] at z
  have j := (lintegral_eq_zero_iff (Occupation.read_meas MeasurableSet.univ f)).mp
    (nonpos_iff_eq_zero.mp z)
  filter_upwards [j] with s h
  by_contra x
  have k : s.2.2 ∈ Kᶜ := fun a => x (mem_closedBall_zero_iff.mp a)
  simp [Occupation.read,G,k] at h

theorem actual_zone (r : Measurement d) (reg : Cuts.Regular D) (i : Fin 4) (k : Collar B)
    (ℓ : ℝ) : ∀ᵐ s ∂occupied D r.system i 0 10, s ∈ zoneCap k ℓ L :=
  (actual_cap r reg i).mono fun _ h _ => h

end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

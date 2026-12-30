/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableSweep

/-! # Scale-independent inverse-momentum budgets on any moving shell -/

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

def powerCap (N L : ℝ) (n : ℕ) :=
  (10 * ∫⁻ p, Occupation.ofReal (Occupation.power n) p ∂ceilingLaw N L).toReal

theorem powerCap_nonneg (N L : ℝ) (n : ℕ) : 0 ≤ powerCap N L n := ENNReal.toReal_nonneg

theorem powerCap_finite (N L : ℝ) {n : ℕ} (p : n < 3) :
    (10 * ∫⁻ z, Occupation.ofReal (Occupation.power n) z ∂ceilingLaw N L) < ⊤ := by
  have h : IntegrableOn (Occupation.power n) (closedBall (0:Space) L) :=
    (Occupation.local_power p (L+1)).mono_set (closedBall_subset_ball (lt_add_one _))
  have c : Integrable (Occupation.power n) (ceilingLaw N L) :=
    h.smul_measure ENNReal.ofReal_ne_top
  exact ENNReal.mul_lt_top (by norm_num)
    ((hasFiniteIntegral_iff_ofReal (ae_of_all _ (Occupation.nonneg n))).mp c.2)

theorem powerCap_real (N L : ℝ) {n : ℕ} (p : n < 3) :
    powerCap N L n = 10 * (10^20 * max N 0) *
      ∫ z in closedBall (0:Space) L, Occupation.power n z := by
  have h : IntegrableOn (Occupation.power n) (closedBall (0:Space) L) :=
    (Occupation.local_power p (L+1)).mono_set (closedBall_subset_ball (lt_add_one _))
  rw [powerCap,ceilingLaw,lintegral_smul_measure,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal',mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 10^20),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (Occupation.nonneg n)) h.aestronglyMeasurable]
  norm_num [Occupation.ofReal]
  ring

theorem sweep_real (r : Measurement d) (reg : Cuts.Regular D) (m : MeasurableSet A)
    (i : Fin 4) {n : ℕ} (p : n < 3) :
    (∫ s, Occupation.display A (Occupation.power n) s ∂occupied D r.system i 0 10) ≤
      volume.real (A ∩ D) * powerCap (b.P.A+10*b.N) L n := by
  have h := sweep r reg m i (G:=Occupation.ofReal (Occupation.power n))
    (Occupation.measurable n).ennreal_ofReal
  have j := ENNReal.toReal_mono
    (ENNReal.mul_lt_top (lt_of_le_of_lt (measure_mono inter_subset_right) reg.bd.measure_lt_top)
      (powerCap_finite _ _ p)).ne h
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (Occupation.display_nonneg A (Occupation.nonneg n)))
    (Occupation.display_meas m (Occupation.measurable n)).aestronglyMeasurable,
    Occupation.display_read]
  rw [ENNReal.toReal_mul] at j
  exact j

end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

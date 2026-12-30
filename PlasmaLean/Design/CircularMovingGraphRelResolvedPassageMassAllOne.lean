/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassPositive
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalClock
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalStocks
public import PlasmaLean.Design.CircularMovingGraphRelRadialPopulation

/-! # A common interior time with positive population of all four thermal species -/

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

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage


variable {a : Preparation}

/-- At one second, even the thermal helium stock exceeds three per
thousand initial electrons. This bound comes from the burn floor and
the transfer ceiling in the homogeneous model. -/
theorem one_second (x : Zone a c 1) (i : Fin 4) :
    0.003 < (speciesLaw x i.castSucc.castSucc 1).real univ := by
  have z : (1:ℝ) ∈ I := by norm_num [I]
  rw [Operation.population x z i]
  obtain ⟨d,t,s,e⟩ := x.particle_counts z
  have lo := x.burn_floor z
  have hi := x.burn_cap z
  have j := x.transfer_scaled z
  change 3 * x.s.fast 1 ≤ 0.00652*1 at j
  have a := (x.emissions z).1
  change (x.helium 1).real univ + (x.s.burn 1 - x.s.fast 1) = x.s.burn 1 at a
  fin_cases i
  · change 0.003 < (x.deuterons 1).real univ
    linarith only [d,hi]
  · change 0.003 < (x.tritons 1).real univ
    linarith only [t,hi]
  · change 0.003 < (x.electrons z).real univ
    linarith only [e]
  change 0.003 < (x.slow 1).real univ
  linarith only [a,s,j,lo]

theorem occupied_momentum (x : Zone a c 1) (i : Fin 4) :
    ∃ p : Space, 0 < Gross.density x i (1,p) := by
  have z : (1:ℝ) ∈ I := by norm_num [I]
  let j := i.castSucc.castSucc
  have e := (inventory x j).eval 1 z (fun _ => 1) measurable_const
  rw [integral_const,smul_eq_mul,mul_one] at e
  by_contra! h
  have q (p : Space) : (inventory x j).f 1 p * 1 = 0 := by
    have t := h p
    unfold Gross.density at t
    rw [mul_one]
    exact (mul_eq_zero.mp (le_antisymm t (Gross.density_nonneg x _ z p))).resolve_left
      (by positivity)
  rw [show (fun p => (inventory x j).f 1 p * 1) = fun _ => 0 from funext q,integral_zero] at e
  exact (show (0:ℝ) < (speciesLaw x j 1).real univ from
    lt_trans (by norm_num) (one_second x i)).ne e

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

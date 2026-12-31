/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalInitial
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallDiffusionPrice

/-! # Physical budgets for arrivals including all thermal creation events -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {D U : Set Space} {i : Fin 4} {E P : Measure Book}
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

/-- Integrated field estimate in SI units, in the convention of
`WallBudget.energy`. The interval lasts ten seconds. -/
def energy (x : Zone v.a c 1) (J : Gaps u) (ε w Λ : ℝ) (S : ℝ → Ray.MatrixField) :=
  10 * ((electricUnit ε)^2 * (SI.light^3 * (2 * initialEnergy x J ε w Λ S)))

/-- Total number of positive path entries allowed by the launch and
the ten-second electron gate. No count of recrossings enters this cost. -/
def entries (b : Family J x (Spatial.chargeUnit ε) M 10) (S : ℝ → Ray.MatrixField)
    (w Λ : ℝ) (i : Fin 4) :=
  (share i + 10 * WallBirth.bound b.P) * count x J ε w Λ S

/-- Upper bound for integrated force on active phase records. -/
def force (b : Family J x (Spatial.chargeUnit ε) M 10) (S : ℝ → Ray.MatrixField)
    (w Λ L : ℝ) (i : Fin 4) :=
  |Collar.coupling i| * Real.sqrt (2 * energy x J ε w Λ S) *
    Real.sqrt ((10^20 * phaseCap b.P b.N L) * (10 * entries b S w Λ i))

variable {r : Measurement d} {s : SI.System univ}

/-- Field energy on any physical observation set is bounded by the
complete energy of the launch, independent of the angular rates. -/
theorem Global.energy_le (g : Global r s) (D : Set Space) (n : ∀ i, 0 ≤ α i) :
    WallBudget.energy D s ≤ energy x J ε w Λ S := by
  let K := (electricUnit ε)^2 * (SI.light^3 * (2 * initialEnergy x J ε w Λ S))
  have h : (∫ _t in I, K) = energy x J ε w Λ S := by
    rw [setIntegral_const,smul_eq_mul,I,Real.volume_real_Icc]
    norm_num [K,energy]
  refine le_trans ?_ h.le
  refine integral_mono_of_nonneg ?_ (integrable_const K) ?_
  · exact ae_of_all _ fun _ => integral_nonneg fun _ => by positivity
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (g.slice D ht).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (total_le r n ht) (pow_nonneg light_pos.le 3)) (sq_nonneg _))

/-- Both initial and later cohorts are included. Only the electron
law is needed to bound their combined number. -/
theorem Global.incoming_le (g : Global r s) (a : Cuts.Regular D)
    (e : Process D s 2 E) (i : Fin 4) :
    (incoming D s i 0 10).real univ ≤ entries b S w Λ i := by
  have p := (WallBirth.bound_pos b.P).le
  refine (WallBudget.population g.gate.1 g.gate.2 a e i p).trans ?_
  have h := (g.stock_le D i).trans_eq (shares r i)
  have j := (g.stock_le D 2).trans_eq (count_eq r)
  refine (add_le_add h (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left j (by norm_num : (0:ℝ) ≤ 10)) p)).trans_eq ?_
  unfold entries
  ring

/-- Both coefficients in the stopped-test bound are now measured from
initial data and the kinetic aperture alone. -/
theorem Global.budget (g : Global r s) (a : Cuts.Regular D)
    (q : Process D s i P) (e : Process D s 2 E) (n : ∀ i, 0 ≤ α i) :
    WallDiffusion.Budget D s i (entries b S w Λ i) (force b S w Λ L i) := by
  have u := g.incoming_le a e i
  have p := (number_nonneg s i (0,0)).trans (g.number i (0,0))
  refine ⟨u,(WallBudget.acceleration a q p (ae_of_all _ (g.number i))).trans ?_⟩
  unfold force
  gcongr
  exact g.energy_le D n

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

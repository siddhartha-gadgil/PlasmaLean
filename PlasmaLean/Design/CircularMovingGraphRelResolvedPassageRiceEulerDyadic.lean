/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerTori
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLower
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceUpper

/-! # Dyadic refinement of the passage grids -/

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

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Tally

/-- Mesh parameter for step `2⁻ⁿ` on the whole pulse. -/
def mesh (n : ℕ) := 2^n - 1

theorem mesh_succ (n : ℕ) : mesh (n+1) = 2 * mesh n + 1 := by
  unfold mesh
  rw [pow_succ]
  have h : 0 < (2:ℕ)^n := by positivity
  omega

theorem mesh_top : Tendsto mesh atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro k
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ)<2 by decide)).eventually
    (eventually_ge_atTop (k+1))] with n l
  change k+1 ≤ 2^n at l
  unfold mesh
  omega

def step (n j : ℕ) := Icc (instant (tick n j)) (instant (tick n (j+1)))

variable {n j : ℕ}

theorem order (h : j < 10*(n+1)) :
    instant (tick n j) ≤ instant (tick n (j+1)) := instant_le.mpr (tick_step h).1

theorem sub_interval (_h : j < 10*(n+1)) : step n j ⊆ I :=
  Icc_subset_Icc (tick n j).property.1 (tick n (j+1)).property.2

theorem skip (h : j ≤ 10*(n+1)) :
    instant (tick (2*n+1) (2*j)) = instant (tick n j) := by
  rw [tick_time (by omega : 2*j ≤ 10*(2*n+1+1)),tick_time h]
  push_cast
  field_simp
  ring

theorem halves (h : j < 10*(n+1)) :
    step (2*n+1) (2*j) ⊆ step n j ∧ step (2*n+1) (2*j+1) ⊆ step n j := by
  have a := order (n:=2*n+1) (j:=2*j) (by omega)
  have b := order (n:=2*n+1) (j:=2*j+1) (by omega)
  have e := skip (n:=n) (j:=j+1) h
  rw [show 2*(j+1)=2*j+1+1 by omega] at e
  exact ⟨Icc_subset_Icc (skip h.le).ge (b.trans_eq e),
    Icc_subset_Icc ((skip h.le).ge.trans a) e.le⟩

theorem pairs (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (2*n), f j) =
      ∑ j ∈ Finset.range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,Finset.sum_range_succ,
      Finset.sum_range_succ,ih,Finset.sum_range_succ,add_assoc]

end Tally

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

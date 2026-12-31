/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeQuadratic
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallExpContact

/-! # Exponential arrival and energy estimates for fixed prepared launches -/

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
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {D U : Set Space} {i : Fin 4} {E P : Measure Book}

variable {δ l : ℝ} {Q : Fin 4 → Measure Book}

/-- Sufficient scattering coefficients for an exponential contact bound.
The two energetic product slots need no rates in this implication. -/
def Guard (ε K L δ l : ℝ) (α : Fin 6 → ℝ) :=
  ∀ i : Fin 4, WallDiffusion.expPrice i L δ (capForce ε K i) l ≤ α i.castSucc.castSucc

namespace Physical
variable (r : Physical d L hi α K)

theorem positive_cap (b : Family J x (Spatial.chargeUnit ε) M 10) (hl : b.Q ≤ L) :
    0 < L := by
  obtain ⟨_, _, _, _, _, _, _, _, a⟩ := b.compatible
  exact (show (0:ℝ) < 215000 by norm_num).trans_le ((le_max_left _ _).trans (a.trans hl))

theorem species_tail (hl : b.Q ≤ L) (reg : Cuts.Regular D)
    (q : Process D r.system i P) (e : Process D r.system 2 E)
    (k : 0 ≤ K) (a : 1 ≤ l) (g : 240 * WallBirth.bound b.P ≤ l)
    (f : Guard ε K L δ l α) (pos : 0 < δ)
    (sep : ∀ x ∈ U, ∀ z ∈ launchSet v w Λ, δ ≤ dist x z) :
    WallDiffusion.arrivals P U ≤
      3 * (share i * count x J ε w Λ S + count x J ε w Λ S) * Real.exp (-l / 2) := by
  have z := WallDiffusion.exponential reg q e (launch_compact v w d.length) pos sep
    r.gate.1 (WallBirth.bound_pos _).le a g (r.launch_support _ i) (r.launch_support _ 2)
    (positive_cap b hl) (r.occupied_support reg i) (r.occupied_support reg 2)
    (r.frequency i) (r.frequency 2) (capForce_nonneg ε k i) (capForce_nonneg ε k 2)
    (ae_of_all _ (r.force_bound i)) (ae_of_all _ (r.force_bound 2)) (f i) (f 2)
  have t := (r.stock_le D i).trans_eq (d.shares r.traces i)
  have u := (r.stock_le D 2).trans_eq (d.count_eq r.traces)
  exact z.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add t u) (by norm_num)) (Real.exp_pos _).le)

/-- The four shares sum to two. One additional launch electron per
species pays for the total contribution of positive source histories. -/
theorem exp_visits (hl : b.Q ≤ L) (reg : Cuts.Regular D)
    (q : ∀ i, Process D r.system i (Q i))
    (k : 0 ≤ K) (a : 1 ≤ l) (g : 240 * WallBirth.bound b.P ≤ l)
    (f : Guard ε K L δ l α) (pos : 0 < δ)
    (sep : ∀ x ∈ U, ∀ z ∈ launchSet v w Λ, δ ≤ dist x z) :
    impact Q U (count x J ε w Λ S) ≤ 18 * Real.exp (-l / 2) := by
  refine (div_le_iff₀ r.count_pos).mpr ((Finset.sum_le_sum fun i _ =>
    r.species_tail hl reg (q i) (q 2) k a g f pos sep).trans_eq ?_)
  rw [Fin.sum_univ_four]
  norm_num [share]
  ring

/-- The specific kinetic energy counts only the first contact during
the lifetime of each thermal particle, including tangential arrivals. -/
theorem exp_joules (hl : b.Q ≤ L) (reg : Cuts.Regular D)
    (q : ∀ i, Process D r.system i (Q i))
    (k : 0 ≤ K) (a : 1 ≤ l) (g : 240 * WallBirth.bound b.P ≤ l)
    (f : Guard ε K L δ l α) (pos : 0 < δ) (o : IsClosed U)
    (sep : ∀ x ∈ U, ∀ z ∈ launchSet v w Λ, δ ≤ dist x z) :
    WallArrival.specific Q U (count x J ε w Λ S) ≤
      Fusion.keV * L * (18 * Real.exp (-l / 2)) := by
  exact (r.carried hl reg q o).trans (mul_le_mul_of_nonneg_left
    (r.exp_visits hl reg q k a g f pos sep)
    (mul_nonneg (by norm_num [Fusion.keV]) (positive_cap b hl).le))

end Physical

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

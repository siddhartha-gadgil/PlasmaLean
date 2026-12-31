/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeCarried

/-! # Inverse-square arrival bound at fixed geometry -/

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
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {D U : Set Space} {i : Fin 4} {E P : Measure Book}

def capFee (b : Family J x (Spatial.chargeUnit ε) M 10) (S : ℝ → Ray.MatrixField)
    (w Λ L δ K : ℝ) (i : Fin 4) :=
  WallDiffusion.squarePrice i L δ (Process.slack (WallBirth.bound b.P))
    (entries b S w Λ i) (capSquare b S w Λ K i)

def capCost (b : Family J x (Spatial.chargeUnit ε) M 10) (S : ℝ → Ray.MatrixField)
    (w Λ L δ K : ℝ) :=
  (∑ i, (2 * capFee b S w Λ L δ K i + 80 * WallBirth.bound b.P * capFee b S w Λ L δ K 2)) /
    count x J ε w Λ S

namespace Physical
variable (r : Physical d L hi α K)

variable {δ γ : ℝ} {Q : Fin 4 → Measure Book}

/-- One rate-independent price for each species and for every separated
target, on the same SI solution as the statistical path laws. -/
theorem quadratic (hl : b.Q ≤ L) (reg : Cuts.Regular D)
    (q : Process D r.system i P) (e : Process D r.system 2 E)
    (p : 0 < α i.castSucc.castSucc) (h : 0 < α 2)
    (pos : 0 < δ) (sep : ∀ a ∈ U, ∀ z ∈ launchSet v w Λ, δ ≤ dist a z) :
    WallDiffusion.arrivals P U ≤ 2 * (capFee b S w Λ L δ K i / α i.castSucc.castSucc ^ 2) +
      80 * WallBirth.bound b.P * (capFee b S w Λ L δ K 2 / α 2 ^ 2) := by
  obtain ⟨_, _, _, _, _, _, _, _, a⟩ := b.compatible
  have l := (show (0:ℝ) < 215000 by norm_num).trans_le ((le_max_left _ _).trans (a.trans hl))
  exact WallDiffusion.quadratic reg q e (launch_compact v w d.length) pos sep
    r.gate.1 r.gate.2 (WallBirth.bound_pos _).le (r.launch_support _ i) (r.launch_support _ 2)
    l (r.occupied_support reg i) (r.occupied_support reg 2) p (r.frequency i) h (r.frequency 2)
    (r.paid reg q e) (r.paid reg e e)

theorem decay (hl : b.Q ≤ L) (reg : Cuts.Regular D)
    (q : ∀ i, Process D r.system i (Q i))
    (pg : 0 < γ) (fl : Floor γ α) (pos : 0 < δ)
    (sep : ∀ a ∈ U, ∀ z ∈ launchSet v w Λ, δ ≤ dist a z) :
    impact Q U (count x J ε w Λ S) ≤ capCost b S w Λ L δ K / γ ^ 2 := by
  have pe : γ ≤ α 2 := fl 2
  have k := WallBirth.bound_pos b.P
  have l (i : Fin 4) : 0 ≤ capFee b S w Λ L δ K i := by
    have m := r.paid reg (q i) (q 2)
    exact WallDiffusion.squarePrice_nonneg i L pos (Process.slack_bounds k.le).1
      (measureReal_nonneg.trans m.entries)
      ((integral_nonneg (fun _ => sq_nonneg _)).trans m.force)
  unfold impact capCost
  rw [div_right_comm _ _ (γ ^ 2)]
  conv_rhs => lhs; rw [Finset.sum_div]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) r.count_pos.le
  refine (r.quadratic hl reg (q i) (q 2) (pg.trans_le (fl i))
    (pg.trans_le pe) pos sep).trans ?_
  rw [add_div, mul_div_assoc, mul_div_assoc (80 * _)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (l i) (by positivity)
      (pow_le_pow_left₀ pg.le (fl i) _)) (by norm_num))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (l 2) (by positivity)
      (pow_le_pow_left₀ pg.le pe _)) (by positivity))

/-- The same price also controls thermal kinetic energy at first
contact with a closed set per launch electron. This describes free
trajectories at first approach to a target, with no wall law assumed. -/
theorem joules (hl : b.Q ≤ L) (reg : Cuts.Regular D)
    (q : ∀ i, Process D r.system i (Q i))
    (pg : 0 < γ) (fl : Floor γ α) (pos : 0 < δ) (o : IsClosed U)
    (sep : ∀ a ∈ U, ∀ z ∈ launchSet v w Λ, δ ≤ dist a z) :
    WallArrival.specific Q U (count x J ε w Λ S) ≤
      Fusion.keV * L * capCost b S w Λ L δ K / γ ^ 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, a⟩ := b.compatible
  have l : (0:ℝ) ≤ L :=
    (show (0:ℝ) ≤ 215000 by norm_num).trans ((le_max_left _ _).trans (a.trans hl))
  rw [mul_div_assoc]
  exact (r.carried hl reg q o).trans (mul_le_mul_of_nonneg_left (r.decay hl reg q pg fl pos sep)
    (mul_nonneg (by norm_num [Fusion.keV]) l))

end Physical

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

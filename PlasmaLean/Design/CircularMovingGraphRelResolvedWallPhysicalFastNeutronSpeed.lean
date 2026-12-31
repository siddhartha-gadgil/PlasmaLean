/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronBand

/-! # Flight times from the laboratory neutron energy shell -/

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

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Ballistic
open Pulse.Sample MaxwellGroup
variable {φ : Point → ℝ} {t T K : ℝ} {Z V : ℝ → RelJump.Square}

namespace Passage
variable {A : Set Space} {q : Space → ℝ} {R : Cloud}

theorem speed_window {p : Space}
    (h : Kernel.kineticTest Collision.N p ∈ Ioo (11489:ℝ) 16290) :
    ‖speed p‖ ∈ Ioo (1/6.454 : ℝ) 0.184 := by
  let E := Collision.H Collision.N p
  have j := Collision.masses.2.2.2.2
  have m := Collision.positive.2.2.2
  obtain ⟨a,b⟩ := h
  change (11489:ℝ) < E - Collision.N at a
  change E - Collision.N < 16290 at b
  have e : 0 < E := by linarith
  have eq : E^2 = Collision.N^2 + ‖p‖^2 := Real.sq_sqrt (by positivity)
  have g : 0 ≤ ‖p‖ := norm_nonneg _
  have s : 0 < E^2 := sq_pos_of_pos e
  have u : Collision.N < (939566/951055:ℝ) * E := by linarith only [a,j.2]
  have v : (939565/955855:ℝ) * E < Collision.N := by linarith only [b,j.1]
  change ‖(E⁻¹) • p‖ ∈ _
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr e).le,mul_comm,← div_eq_mul_inv]
  constructor
  · apply (lt_div_iff₀ e).mpr
    apply lt_of_pow_lt_pow_left₀ 2 g
    linarith only [s,eq,pow_le_pow_left₀ m.le u.le 2]
  apply (div_lt_iff₀ e).mpr
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  linarith only [s,eq,pow_le_pow_left₀ (by positivity) v.le 2]

theorem passed_of_size {D : ℝ} (d : 0 ≤ D) (a : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D)
    (u : s < t-6.454*D) {x p : Space} (i : x ∈ A)
    (h : Kernel.kineticTest Collision.N p ∈ Ioo (11489:ℝ) 16290) :
    passed A true t s (x,p) := by
  have k : 0 < t-s := by linarith
  have j : D < (t-s)*(1/6.454) := by linarith
  refine ⟨i,fun l => ?_⟩
  have v := j.trans (mul_lt_mul_of_pos_left (speed_window h).1 k)
  have g := a _ l x i
  change dist (x+(t-s) • speed p) x ≤ D at g
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg k.le] at g
  exact v.not_ge g

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

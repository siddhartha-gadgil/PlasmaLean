/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastTrajectory

/-! # A common comparison of any two radial trajectories -/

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

/-- Comparing two radial trials on the same regularization of the
same solution removes both the electromagnetic fields and the transient
angular layer from the uniqueness estimate. -/
theorem Controlled.pair (h : Controlled d L hi) (p : Populated d L hi) :
    ∃ K ≥ (1:ℝ), ∀ {η ρ : ℝ} {χ ψ : Weight},
      0 < η → 0 < ρ → ∀ (u : LocalError d L hi η χ) (v : LocalError d L hi ρ ψ),
      ∀ t ∈ Icc (0:ℝ) 10, dist (curve u.trial.test t) (curve v.trial.test t) ≤ η*K + ρ*K := by
  obtain ⟨k,_,w⟩ := h.comparison
  refine ⟨max 1 k,le_max_left _ _,?_⟩
  intro η ρ χ ψ a b u v t ht
  apply dist_of_bound (curve_ae u.trial.test t) (curve_ae v.trial.test t)
  rcases ht.1.eq_or_lt with e|e
  · subst t
    have c := u.choose_spec.1.sub v.choose_spec.1
    rw [sub_sub_sub_cancel_right] at c
    exact c.mono (add_le_add
      (le_mul_of_one_le_right a.le (le_max_left ..))
      (le_mul_of_one_le_right b.le (le_max_left ..)))
  have j : t ∈ Ioc (0:ℝ) 10 := ⟨e,ht.2⟩
  obtain ⟨α,⟨r⟩,k₀,k₁⟩ := (p.and ((w t j η a χ u).and (w t j ρ b ψ v))).exists
  obtain ⟨n,m,o⟩ := ((k₀ r).and (k₁ r)).exists
  have c := (m t (left_mem_Icc.mpr ht.2)).swap.add (o t (left_mem_Icc.mpr ht.2))
  simp only [Angular.discrepancy,sub_add_sub_cancel] at c
  exact c.mono (add_le_add
    (mul_le_mul_of_nonneg_left (le_max_right ..) a.le)
    (mul_le_mul_of_nonneg_left (le_max_right ..) b.le))

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

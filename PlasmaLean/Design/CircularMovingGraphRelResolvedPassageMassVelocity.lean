/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassBand
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidBound

/-! # A coercive angular velocity pairing on a transverse momentum ball -/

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


theorem velocity_eq (i : Fin 4) (p m : Space) {t : ℝ} (ht : 0 < t) :
    t * Rapid.weight i t p * ⟪p,m⟫ * ⟪SI.speed i p,m⟫ =
      (‖p‖^2)^2 / (2 * Cuts.Capped.shellEnergy t⁻¹ p) * ⟪SI.speed i p,m⟫^2 := by
  have e := Rapid.energy_pos (SI.rest_pos i) p
  have a := Rapid.energy_pos (inv_pos.mpr ht) p
  rw [Rapid.weight,SI.speed,Cuts.Capped.speedField,real_inner_smul_left,real_inner_smul_left]
  field_simp

theorem velocity_nonneg (i : Fin 4) (p m : Space) {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ t * Rapid.weight i t p * ⟪p,m⟫ * ⟪SI.speed i p,m⟫ := by
  have q := zero_lt_one.trans_le ht
  rw [velocity_eq i p m q]
  have := Rapid.energy_pos (inv_pos.mpr q) p
  positivity

theorem Band.velocity {a : Preparation} {x : Zone a c 1} {j : PulseSpecies}
    (k : Band x j n) :
    ∃ C > (0:ℝ), ∀ p ∈ ball k.centre k.radius, ∀ m : Space, dist m n < k.ε →
      ∀ t : ℝ, 1 ≤ t → C ≤ t * Rapid.weight (position j) t p *
        ⟪p,m⟫ * ⟪SI.speed (position j) p,m⟫ := by
  have m := k.edge
  have a := k.positive
  refine ⟨(k.κ^2)^2/(2*(k.M+1))*k.κ^2,by positivity,?_⟩
  intro p hp u hu t ht
  obtain ⟨r,g,b⟩ := k.transverse p hp u hu
  have q := zero_lt_one.trans_le ht
  rw [velocity_eq _ _ _ q]
  have e := Rapid.energy_pos (inv_pos.mpr q) p
  have z := (Rapid.energy_le (inv_pos.mpr q) p).trans (add_le_add b (inv_le_one_of_one_le₀ ht))
  refine mul_le_mul (div_le_div₀ ?_ ?_ (by positivity) ?_) ?_ (sq_nonneg _) (by positivity)
  · exact sq_nonneg _
  · exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ a.le g 2) 2
  · exact mul_le_mul_of_nonneg_left z (by norm_num)
  · simpa only [sq_abs] using pow_le_pow_left₀ a.le r 2

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

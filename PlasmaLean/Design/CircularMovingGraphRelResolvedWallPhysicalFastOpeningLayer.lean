/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOpeningRim
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedStrong

/-! # The initial-layer correction decays uniformly after each positive delay -/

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


namespace Charged

/-- At a charged slot the angular profile depends only on its own
exposure. Unobserved neutron data may be filled by a charged exposure. -/
theorem exposure_unit (x : Zone v.a c 1) (e : ℝ) (D : Data)
    (α : Fin 6 → ℝ) (t : ℝ) (z : Species.Phase) (u : z.2.1 ≠ 5) :
    spin x e D (replace (fun i => α i * t)) 1 z = spin x e D α t z := by
  unfold spin Angular.angular limitTrace Angular.evolve
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [replace]
  rw [ite_eq_right u]
  congr 2
  ring

/-- The charged part of the angular layer disappears uniformly after
a fixed positive delay as the five charged strengths increase. -/
theorem layer_decay (d : Loaded b W S w Λ) (p : 0 < s) (e : 0 < η) :
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, i ≠ 5 → H ≤ α i) → ∀ t ≥ s,
      Bound ((Mild.marked slots).indicator
        (spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α t -
          radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))))) η := by
  obtain ⟨B,j,h⟩ := large (spin_strong d.profile.data e one_pos)
  refine ⟨B/s,div_pos j p,?_⟩
  intro α a t ht
  have k (i : Fin 6) (m : i ≠ 5) : B ≤ α i * t :=
    ((div_le_iff₀ p).mp (a i m)).trans
      (mul_le_mul_of_nonneg_left ht ((div_pos j p).le.trans (a i m)))
  apply (bound (h (fun i => α i * t) k)).congr
  filter_upwards with z
  by_cases v : z ∈ Mild.marked slots
  · rw [indicator_of_mem v,indicator_of_mem v,Pi.sub_apply,Pi.sub_apply,
      exposure_unit _ _ _ α t z v]
  rw [indicator_of_notMem v,indicator_of_notMem v]

end Charged
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

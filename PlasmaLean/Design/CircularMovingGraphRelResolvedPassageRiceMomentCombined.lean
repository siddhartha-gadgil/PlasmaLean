/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceMomentPool

/-! # The same estimates for the pooled return times -/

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

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}


variable {B C H δ₀ δ a Z₀ : ℝ} {U : Set Space} {p r h : ℝ}

private theorem mix {x y z n m o l r : ℝ} (e : x = y+z) (f : n = m+o)
    (u : 0 < m ∧ y/m ∈ Icc l r) (v : 0 < o ∧ z/o ∈ Icc l r) :
    0 < n ∧ x/n ∈ Icc l r := by
  have h := add_pos u.1 v.1
  rw [e,f]
  refine ⟨h,(le_div_iff₀ h).mpr ?_,(div_le_iff₀ h).mpr ?_⟩
  · rw [mul_add]
    exact add_le_add ((le_div_iff₀ u.1).mp u.2.1) ((le_div_iff₀ v.1).mp v.2.1)
  rw [mul_add]
  exact add_le_add ((div_le_iff₀ u.1).mp u.2.2) ((div_le_iff₀ v.1).mp v.2.2)

theorem Directed.pooled (h : Directed P A U i ℓ a B C δ Z₀)
    (k : 1 ≤ a*δ) {w : ℝ} (v : w ∈ Icc (0:ℝ) 1) (u : 0 < p) :
    0 < traffic P A - w*lag P A 10 ∧
    pooledMoment P A w p ∈ Moment.band B C δ p a := by
  exact mix (by rw [(h.powers_sum u).2,h.lag_sum]; ring)
    (by rw [h.traffic_sum,h.lag_sum]; ring)
    (h.moments abs_one k v u) (h.moments (σ:=-1) (by simp) k v u)

end Encounter
end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

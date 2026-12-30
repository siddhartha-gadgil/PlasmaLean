/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortReversal

/-! # An expected short-gap bound before estimating the generator -/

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

variable {k : Preparation} {j : Chart A X} {ξ : Zone k c 1} {δ η : ℝ}

namespace Detector

def sensor (Y : SI.System W) (i : Fin 4) {r : ℝ} (p : 0 < r) (y : Space) :=
  Kinetic.tensor Y i (fun _ => 1) (fun _ => 1) (bump p y)

theorem sensor_value (Y : SI.System W) (i : Fin 4) {r : ℝ} (p : 0 < r) (y : Space) :
    (sensor Y i p y).1 = shutter p y := by
  ext s
  simp [sensor,Kinetic.tensor,pairRead,shutter]

theorem sensor_mem (Y : SI.System W) (i : Fin 4) {r : ℝ} (p : 0 < r) (y : Space) :
    sensor Y i p y ∈ tests Y i :=
  tensor_mem Y i contDiff_const contDiff_const (bump p y).contDiff

theorem sensor_admissible (D : Set Space) (Y : SI.System W) (i : Fin 4) {r : ℝ}
    (p : 0 < r) (y : Space) : admissible D Y i (sensor Y i p y) := by
  intro s _
  rw [sensor_value]
  exact ⟨(bump p y).nonneg,(bump p y).le_one⟩

end Detector

open Detector

theorem Screen.cover (o : Screen j ξ i δ) (p : 0 < ℓ) (k : |σ| = 1)
    (h : Good (Gross.region A ℓ) i z) (d : CausalPath z)
    (a : Positioned (j.scale p) ξ i σ z) (b : Positioned (j.scale p) ξ i (-σ) z)
    (e : SI.light * Δ ≤ ℓ * o.r) :
    ((quick (Gross.region A ℓ) σ Δ z).card : ℝ) ≤
      ((small (j.scale p) ξ i σ δ z).card : ℝ) +
      ∑ y ∈ o.points, ((seen (Gross.region A ℓ) σ Δ (shutter o.pos y) z).card : ℝ) := by
  let E := small (j.scale p) ξ i σ δ z
  let F := fun y => seen (Gross.region A ℓ) σ Δ (shutter o.pos y) z
  have q : quick (Gross.region A ℓ) σ Δ z ⊆ E ∪ o.points.biUnion F := by
    intro t m
    rw [Finset.mem_union,Finset.mem_biUnion]
    exact or_iff_not_imp_left.mpr (o.witness p k h d a b e m)
  exact_mod_cast (Finset.card_le_card q).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _))

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortInterval

/-! # A single occupation bound controls all completed drops -/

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

namespace Detector
variable {B E : Set Space} {u : Jet Phase} {g : Phase → ℝ} {n j : ℕ}

def bill (A : Set Space) (Δ : ℝ) (u : Jet Phase) (n : ℕ) (z : Kinetic.Book) :=
  Kinetic.along (cost (wide A Δ) u.2.1) 0 10 z - centeredSum (band A Δ) u n z

def count (A : Set Space) (Δ : ℝ) (g : Phase → ℝ) (n : ℕ) (z : Kinetic.Book) :=
  (drops (reading g z n) (near (band A Δ) z n) (10*(n+1))).card

theorem compare_step (d : CausalPath z) (v : j < 10*(n+1))
    (q : 1 / ((n:ℝ)+1) ≤ Δ)
    (e : ∀ a : I, realCorrected u a z = compensatedAt u a z)
    (m : IntegrableOn (fun t => u.2.1 (travel z t)) (lived z))
    (k : IntegrableOn (fun t => cost (wide A Δ) u.2.1 (travel z t)) (lived z)) :
    charge (reading u.1 z n) (near (band A Δ) z n) j + centeredStep (band A Δ) u n j z ≤
      Kinetic.along (cost (wide A Δ) u.2.1)
        (Kinetic.instant (tick n j)) (Kinetic.instant (tick n (j+1))) z := by
  unfold centeredStep charge
  by_cases b : z ∈ active (band A Δ) u.1 n j
  · rw [indicator_of_mem b,ite_eq_left (show armed (reading u.1 z n) (near (band A Δ) z n) j from b),
      Pi.sub_apply,e,e,compensatedAt,compensatedAt]
    dsimp only [sampleInstant,reading]
    have a := localized d v q (location b) m k
    have l : Kinetic.instant (tick n j) ≤ Kinetic.instant (tick n (j+1)) :=
      instant_le.mpr (tick_step v).1
    rw [along_add m (show 0 ≤ Kinetic.instant (tick n j) from (tick n j).property.1) l]
    linarith
  rw [indicator_of_notMem b,ite_eq_right
      (show ¬armed (reading u.1 z n) (near (band A Δ) z n) j from b),zero_add]
  exact integral_nonneg fun _ => cost_pos _ _ _

theorem compare (d : CausalPath z) (q : 1 / ((n:ℝ)+1) ≤ Δ)
    (e : ∀ a : I, realCorrected u a z = compensatedAt u a z)
    (m : IntegrableOn (fun t => u.2.1 (travel z t)) (lived z))
    (k : IntegrableOn (fun t => cost (wide A Δ) u.2.1 (travel z t)) (lived z))
    (b : ∀ t ∈ I, u.1 (travel z t) ≤ 1) :
    (count A Δ u.1 n z : ℝ) ≤ bill A Δ u n z := by
  have x (l : ℕ) (r : l ≤ 10*(n+1)) :
      (∑ j ∈ Finset.range l, (charge (reading u.1 z n) (near (band A Δ) z n) j +
        centeredStep (band A Δ) u n j z)) ≤
      Kinetic.along (cost (wide A Δ) u.2.1) 0 (Kinetic.instant (tick n l)) z := by
    induction l with
    | zero => simp [Kinetic.along]
    | succ j ih =>
      have a : 0 ≤ Kinetic.instant (tick n j) := (tick n j).property.1
      have g : Kinetic.instant (tick n j) ≤ Kinetic.instant (tick n (j+1)) :=
        instant_le.mpr (tick_step (j:=j) r).1
      rw [Finset.sum_range_succ,along_add k a g]
      exact add_le_add (ih (Nat.le_of_succ_le r)) (compare_step d r q e m k)
  apply le_trans (budget (v:=reading u.1 z n) (fun j => b _ (tick n j).property) _ _)
  apply le_sub_iff_add_le.mpr
  simpa only [centeredSum,tick_end,Finset.sum_add_distrib] using x _ le_rfl

end Detector
end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

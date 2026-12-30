/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRicePocketGrid
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRicePocketBudget

/-! # Area-order return costs from measured short-window visitors -/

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

variable {U : Set Space}

variable {s δ : ℝ}

variable {Q : Fin 4 → Measure Kinetic.Book} {r : Measurement d}

theorem Law.from_bins (h : Law r A X Q) (e : Edge A U ℓ)
    (p : Kinetic.Process D r.system i (Q i)) (a : 0 < δ) (q : 0 < Δ)
    {H : ℝ} (b : 0 ≤ H)
    (g : ∀ s ∈ Icc (1:ℝ) (1+δ), H ≤ (Q i).real (Wait.seen U ℓ Δ s)) :
    δ/3 * H ≤ ∫ z, Encounter.cost A Δ z ∂Q i := by
  obtain ⟨j,_⟩ := h.borel
  obtain ⟨J,t,c⟩ := Capped.grid_exists a q
  have v := (h.data i j.reg.op.measurableSet).budget p e q (h.seen_meas e p Δ) J
  refine le_trans (mul_le_mul_of_nonneg_right t b) (le_trans ?_ v)
  calc
    _ = ∑ _j ∈ J, H * Δ := by rw [Finset.sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum fun n m => mul_le_mul_of_nonneg_right (g _ (c n m)) q.le

theorem Law.scaled_cost (h : Law r A X Q) (e : Edge A U ℓ)
    (p : Kinetic.Process D r.system i (Q i)) (a : 0 < δ) (q : 0 < Δ)
    {H : ℝ} (b : 0 < H) (t : ℝ)
    (g : ∀ s ∈ Icc (1:ℝ) (1+δ),
      H * ℓ^2 * Real.sqrt Δ / Real.sqrt t ≤ (Q i).real (Wait.seen U ℓ Δ s)) :
    (δ/3*H) * ℓ^2 * Real.sqrt Δ / Real.sqrt t ≤ ∫ z, Encounter.cost A Δ z ∂Q i := by
  have z := h.from_bins e p a q (H:=H * ℓ^2 * Real.sqrt Δ / Real.sqrt t) (by positivity) g
  exact le_trans (le_of_eq (by ring)) z

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

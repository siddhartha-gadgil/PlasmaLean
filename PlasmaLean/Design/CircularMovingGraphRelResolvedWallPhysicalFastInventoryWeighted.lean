/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryBudget

/-! # Event-weighted fast-ion heating in arbitrary fixed windows -/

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


namespace Inventory

variable {A : Set Space} {K t : ℝ}

theorem born_le (r : Physical d L hi α K) (A : Set Space) (ht : t ∈ Icc 0 10) :
    (∫ u in (0:ℝ)..t, birth r A u) ≤ 3900 * Stability.burn v.a.p b.P r.cells A t := by
  have g := Operation.produced_meter (P:=b.P) (L:=L) v.a.p b.box
  have j := Operation.events_meter (P:=b.P) (L:=L) v.a.p b.box
  have e : IntervalIntegrable (Stability.count v.a.p b.P r.cells A) volume 0 t :=
    Charged.meter_interval r j ht A
  rw [Stability.burn,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ht.1 (Charged.meter_interval r g ht A)
    (e.const_mul 3900) ?_
  intro u _
  rw [Stability.count,← integral_const_mul]
  exact integral_mono (Charged.meter_space r g u).integrableOn
    ((Charged.meter_space r j u).integrableOn.const_mul 3900)
    (fun z => price v.a.p (r.packed_cells.packed u z))

theorem burn_le (r : Physical d L hi α K) (m : volume A ≠ ⊤) (ht : t ∈ Icc 0 10) :
    Stability.burn v.a.p b.P r.cells A t ≤ 0.676 * volume.real A * t := by
  have j := Operation.events_meter (P:=b.P) (L:=L) v.a.p b.box
  rw [Stability.burn,show 0.676 * volume.real A * t =
    ∫ _ in (0:ℝ)..t, 0.676 * volume.real A by
      rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] ]
  refine intervalIntegral.integral_mono_on ht.1 (Charged.meter_interval r j ht A)
    intervalIntegrable_const ?_
  intro u _
  have k : (∫ z in A, Operation.events v.a.p b.P (r.cells u z)) ≤
      ∫ _ in A, (0.676:ℝ) :=
    integral_mono (Charged.meter_space r j u).integrableOn (integrableOn_const m)
      fun z => event_le v.a.p (r.packed_cells.packed u z) b.compatible.2.2.2.1
  rwa [setIntegral_const,smul_eq_mul,mul_comm] at k

/-- In any fixed measurable regional cut, the event-weighted budget and
both volume consequences hold uniformly over every time prefix. -/
theorem billed (m : MeasurableSet A) (a : volume A ≠ ⊤)
    (c : Charged.Controlled d L hi) (h : Chamber d L hi)
    (f : L ≤ F) (e : 0 < η) :
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc (0:ℝ) 10,
        let A₀ := alphaEnergy v.a.p r.cells A t
        let R₀ := Stability.burn v.a.p b.P r.cells A t
        A₀ ≤ 3900 * R₀ + η*t ∧
        A₀ ≤ (2636.4 * volume.real A + η)*t ∧
        A₀ - 3500 * R₀ ≤ (270.4 * volume.real A + η)*t := by
  obtain ⟨H,j,k⟩ := birth_budget m a c h f e
  refine ⟨H,j,?_⟩
  intro α p q K r t ht
  have w := (k α p q r t ht).trans (add_le_add_left (born_le r A ht) _)
  have z := burn_le r a ht
  exact ⟨w,by linarith only [w,z],by linarith only [w,z]⟩

end Inventory
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

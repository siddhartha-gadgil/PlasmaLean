/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryEmpty
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryFTC

/-! # Integrating fast power on a delayed time window -/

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

variable {A : Set Space} {R K t : ℝ}

def birth (r : Physical d L hi α K) (A : Set Space) (t : ℝ) :=
  ∫ z in A, Operation.produced v.a.p b.P (r.cells t z)

theorem power_eq (r : Physical d L hi α K) (A : Set Space) :
    power r A = fun t => birth r A t - alphaRate v.a.p r.cells A t := by
  ext t
  have g := Charged.meter_space r (Operation.produced_meter v.a.p b.box) t
  have k := Charged.meter_space r (Operation.deposit_meter v.a.p b.box) t
  exact integral_sub g.integrableOn k.integrableOn

theorem birth_nonneg (r : Physical d L hi α K) (A : Set Space) (s : ℝ) :
    0 ≤ birth r A s := by
  have k := Operation.produced_meter (P:=b.P) (L:=L) v.a.p b.box
  exact integral_nonneg (fun z => (k.bound _ (r.packed_cells.packed s z)).1)

theorem integrate (r : Physical d L hi α K) {G V : ℝ → ℝ}
    (g : ContinuousOn G (Icc 0 10)) (pg : 0 ≤ G t)
    (v₀ : ContinuousOn V (Ioo 0 10))
    (z : ∀ u ∈ Ioo 0 10, HasDerivAt G (V u) u)
    (p : ∀ u ∈ Ioo s 10, |power r A u - V u| ≤ η) (k : 0 ≤ s) (j : t ∈ Icc s 10) :
    alphaEnergy v.a.p r.cells A t ≤
      alphaEnergy v.a.p r.cells A s + G s + (∫ u in (0:ℝ)..t, birth r A u) + (t-s)*η := by
  have ht : t ∈ Icc (0:ℝ) 10 := ⟨k.trans j.1,j.2⟩
  have hs : s ∈ Icc (0:ℝ) 10 := ⟨k,j.1.trans j.2⟩
  have d := Operation.deposit_meter (P:=b.P) (L:=L) v.a.p b.box
  have b' := Operation.produced_meter (P:=b.P) (L:=L) v.a.p b.box
  have u : IntervalIntegrable (alphaRate v.a.p r.cells A) volume 0 s :=
    Charged.meter_interval r d hs A
  have a := u.symm.trans (Charged.meter_interval r d ht A)
  have i : IntervalIntegrable (birth r A) volume 0 s :=
    Charged.meter_interval r b' hs A
  have w := i.symm.trans (Charged.meter_interval r b' ht A)
  have sub : Ioo s t ⊆ Ioo (0:ℝ) 10 := Ioo_subset_Ioo k j.2
  have r₀ : IntervalIntegrable (power r A) volume s t := by
    rw [power_eq]; exact w.sub a
  have h := stored j.1 (g.mono (Icc_subset_Icc k j.2)) (v₀.mono sub)
    (fun u v => z u (sub v)) r₀ (fun u h => p u ⟨h.1,h.2.trans_le j.2⟩)
  rw [power_eq,intervalIntegral.integral_sub w a] at h
  have y₀ : 0 ≤ ∫ u in (0:ℝ)..s, birth r A u :=
    intervalIntegral.integral_nonneg k (fun z _ => birth_nonneg r A z)
  rw [alphaEnergy,alphaEnergy,← intervalIntegral.integral_add_adjacent_intervals u a,
    ← intervalIntegral.integral_add_adjacent_intervals i w]
  linarith only [h,y₀,pg]

end Inventory
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

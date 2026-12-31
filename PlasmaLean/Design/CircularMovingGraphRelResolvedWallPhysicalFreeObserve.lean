/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeTen
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeOrigin
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalPrice

/-! # Physical readings of the whole-space rapid pulse -/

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

/-- One all-space kinetic history, chamber, electromagnetic observations and
SI readings. The same fields act on every species. -/
structure Physical (d : Loaded b W S w Λ) (L : ℝ) {F : ℝ}
    (hi : Rel.Collision.A+7000 ≤ F) (α : Fin 6 → ℝ) (K : ℝ) where
  evolution : d.Evolution L hi α
  cells : ℝ → Space → Cell
  traces : evolution.Traced cells
  system : SI.System univ
  thermal : Spatial.Thermal system v.a.p b.P cells
  rate_eq : ∀ i, system.ν i = fun t => α i.castSucc.castSucc / t^3
  sizeE : ∀ t a, ‖system.E t a‖ ≤ |electricUnit ε| * K
  sizeB : ∀ t a, ‖system.B t a‖ ≤ |magneticUnit ε| * K
  fields : ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ a ∂volume,
    let Y := forced (field v d.width d.length) (fun s => -evolution.J s) t (Spatial.back a)
    system.E t a = electricUnit ε • readE Y ∧
      system.B t a = magneticUnit ε • (readB Y + v.H (Dilation.back (SI.light*Λ) a))

variable {K : ℝ} {d : Loaded b W S w Λ}
    {D U : Set Space} {i : Fin 4} {E P : Measure Book}

/-- Take simultaneous all-time representatives of the physical evolution.
The measurement domain is all space. -/
theorem physical (r : d.Evolution L hi α) (n : ∀ i, 0 ≤ α i)
    (o : Observed univ (field v d.width d.length) (v.H ∘ Dilation.back Λ) r.J K)
    (h : o.Every) :
    ∃ g : Physical d L hi α K, g.evolution = r := by
  obtain ⟨_,_,sl⟩ := SheetRun.cube_rates n rfl L
  obtain ⟨z,a⟩ := r.every b.box sl
  obtain ⟨_,R,_,_,pd,j⟩ := Spatial.profiles v.a.p b.P L b.box
  obtain ⟨_,_,sd⟩ := SheetRun.cube_rates n rfl R
  obtain ⟨f⟩ := j a
  refine ⟨⟨r,z,a,system o f pd sd a,Spatial.thermal o f pd sd a,fun _ => rfl,?_,?_,?_⟩,rfl⟩
  · intro t x
    rw [system_E,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (o.bound _ _).1 (abs_nonneg _)
  · intro t x
    rw [system_B,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (o.bound _ _).2 (abs_nonneg _)
  intro t ht
  have m : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
  filter_upwards [m.ae (h t ht)] with a l
  obtain ⟨e,v⟩ := l (mem_univ _)
  dsimp only
  rw [system_E,system_B,e,v,Function.comp_apply,CompleteRun.scale_back]
  exact ⟨rfl,rfl⟩

namespace Physical

variable (r : Physical d L hi α K)

theorem packed_cells : Operation.Cells b.P (b.P.A+10*b.N) L r.cells :=
  ⟨r.traces.meas,fun t z => ⟨b.box,r.traces.box t z,r.traces.fuel t z,r.traces.support t z⟩⟩

/-- The true source obeys both gated birth domination and exact
electron-number balance. -/
theorem gate :
    WallBirth.Inheritance r.system (WallBirth.bound b.P) ∧ WallBirth.Balance r.system :=
  ⟨WallBirth.inheritance r.thermal r.packed_cells,WallBirth.balance r.thermal r.packed_cells⟩

end Physical

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

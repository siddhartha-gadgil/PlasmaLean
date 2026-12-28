/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarReady
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyHighNear

/-! # Blow-up centered at a fixed point of a corrected face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}
open Rel.Transfer (Sensors)
open Fields MaxwellGroup RelJump CoilControl
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open Pulse.Discrepancy.Comparison SheetRun
open PlanarCap (insidePlane)
open scoped NNReal

variable {amp Λ δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
    {s : Sensors} {T₀ P₀ R₀ N Q τ b c : ℝ} {p₀ : 0 ≤ T₀}
    {meas : ∀ i, Measurable (angle i)}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9} {q : AnglePoint}

open PlanarCap Pulse
open Rel.Transfer.Sensors (shift)
variable {p : Space} {I O : Set Space} {B : ℝ → Space} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A+T₀*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F} {S C₀ : ℝ}


/-- A fixed physical point of the dilated interface, with no translation
in the stretched normal coordinate. -/
def mark (Λ : ℕ → ℝ) (p : Space) := PlanarCap.center Λ (fun _ => p) 0

theorem mark_eq (Λ : ℕ → ℝ) (p : Space) (n : ℕ) : mark Λ p n = Λ n • p := by
  simp [mark,PlanarCap.center]

theorem at_mark (g : Tendsto Λ atTop atTop) (p : Space) :
    Tendsto (PlanarCap.reference Λ (mark Λ p)) atTop (𝓝 p) :=
  (zoom_limit g (c := fun _ => p) (d := 0) (w := 0) tendsto_const_nhds
    tendsto_const_nhds 0).congr' (.of_forall fun _ => by simp [zoom,PlanarCap.reference,mark])

structure Marked (w : Device τ b) (p : Space) (I O : Set Space) : Prop where
  pattern : Pattern w.i w.o w.Ψ p 0 I O
  sides : ∀ {Λ : ℕ → ℝ}, Tendsto Λ atTop atTop →
    SideLimit Λ (fun _ => p) 0 (PhaseData.core w.v.R w.v.z) I ∧
    SideLimit Λ (fun _ => p) 0 (PhaseData.core w.v.S w.v.w) O

theorem mark_inner (w : Device τ b) (q : AnglePoint) :
    Marked w (movedPoint w.Ψ w.i q) (insidePlane (movedNormal w.Ψ w.i q) 0) univ := by
  refine ⟨.inl ⟨q,rfl,rfl,rfl⟩,?_⟩
  intro Λ g
  rw [← planes w.wall.reg]
  refine PlanarCap.inner w.wall g tendsto_const_nhds tendsto_const_nhds (fun _ => ?_)
  rw [← w.wall.inner]
  exact surface_sub w.i w.wall.ref.oi w.Ψ (mem_range_self q)

theorem mark_outer (w : Device τ b) (q : AnglePoint) :
    Marked w (movedPoint w.Ψ w.o q) ∅ (insidePlane (movedNormal w.Ψ w.o q) 0) := by
  refine ⟨.inr (.inl ⟨q,rfl,rfl,rfl⟩),?_⟩
  intro Λ g
  rw [← planes w.wall.reg]
  refine PlanarCap.outer w.wall g tendsto_const_nhds tendsto_const_nhds (fun _ => ?_)
  rw [← w.wall.outer]
  exact surface_sub w.o w.wall.ref.oo w.Ψ (mem_range_self q)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

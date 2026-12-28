/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarCoordinates

/-! # Identifying the planar traces in the three-dimensional launch -/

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

/-- A physical inner face gives precisely the reference sheet of the
three-dimensional comparison theorem, with the second coordinate
measuring the transverse conduction current. -/
theorem inner_ready (r : ∀ n, StoppedRun w.v w.H x y e T₀ p₀ par P₀ R₀ N Q L s
      (Λ n) (k n) meas (δ n) (amp n))
    (s₀ : Settings s par M P L c) (cx : (inventory x).Cover M P) (cy : (inventory y).Cover M P)
    (short : T ≤ 10)
    (u : Realization T e M P D Z L w.a.p par angle
      (step (components w.Ψ w.i w.v.F q) (components w.Ψ w.i w.v.G q))
      (plasmaSeed x e) (plasmaSeed y e)) :
    ∃ a : Coordinates, (∀ b, a.O b 1 = ⟪b,secondAxis w.Ψ w.i q⟫) ∧
      (∀ z, a.axial z = ⟪z,outward w.Ψ w.i q⟫) ∧
      SheetRun.Ready r (movedPoint w.Ψ w.i q) 0 (insidePlane (movedNormal w.Ψ w.i q) 0) univ a u := by
  obtain ⟨a,o,align,f,snd⟩ := coordinates w.wall.reg w.i w.v.dom.inner w.wall.first q
  have field (z : ℝ) :
      step (components w.Ψ w.i w.v.F q) (components w.Ψ w.i w.v.G q) z =
        a.O (if z < 0 then w.v.F (movedPoint w.Ψ w.i q) else w.v.G (movedPoint w.Ψ w.i q)) := by
    rw [step,← f,← f]
    split <;> rfl
  refine ⟨a,snd,fun z => ?_,⟨by rwa [neg_zero],inner_agreement align,?_,
    fun _ _ _ _ _ d => d.inner_sheet w.wall align field short s₀ cx cy⟩⟩
  · rw [align,zero_add,real_inner_comm,outward,inner_neg_right]
  intro z
  have sign : z ∈ insidePlane (movedNormal w.Ψ w.i q) 0 ↔ a.axial z < 0 := by
    simp [insidePlane,align]
  by_cases h : a.axial z < 0 <;> simp [SheetRun.step,field,sign,h]

/-- A physical outer face gives precisely the reference sheet of the
three-dimensional comparison theorem, with the second coordinate
measuring the transverse conduction current. -/
theorem outer_ready (r : ∀ n, StoppedRun w.v w.H x y e T₀ p₀ par P₀ R₀ N Q L s
      (Λ n) (k n) meas (δ n) (amp n))
    (s₀ : Settings s par M P L c) (cy : (inventory y).Cover M P)
    (short : T ≤ 10)
    (u : Realization T e M P D Z L w.a.p par angle
      (step (components w.Ψ w.o w.v.G q) (components w.Ψ w.o (w.H+w.v.correction.Y) q))
      (plasmaSeed y e) (vacuumSeed (charges e))) :
    ∃ a : Coordinates, (∀ b, a.O b 1 = ⟪b,secondAxis w.Ψ w.o q⟫) ∧
      (∀ z, a.axial z = ⟪z,outward w.Ψ w.o q⟫) ∧
      SheetRun.Ready r (movedPoint w.Ψ w.o q) 0 ∅ (insidePlane (movedNormal w.Ψ w.o q) 0) a u := by
  obtain ⟨a,o,align,f,snd⟩ := coordinates w.wall.reg w.o w.v.dom.outer w.wall.last q
  have field (z : ℝ) :
      step (components w.Ψ w.o w.v.G q) (components w.Ψ w.o (w.H+w.v.correction.Y) q) z =
        a.O (if z < 0 then w.v.G (movedPoint w.Ψ w.o q) else (w.H+w.v.correction.Y) (movedPoint w.Ψ w.o q)) := by
    rw [step,← f,← f]
    split <;> rfl
  refine ⟨a,snd,fun z => ?_,⟨by rwa [neg_zero],outer_agreement align,?_,
    fun _ _ _ _ _ d => d.outer_sheet w.wall align field short s₀ cy⟩⟩
  · rw [align,zero_add,real_inner_comm,outward,inner_neg_right]
  intro z
  have sign : z ∈ insidePlane (movedNormal w.Ψ w.o q) 0 ↔ a.axial z < 0 := by
    simp [insidePlane,align]
  by_cases h : a.axial z < 0 <;> simp [SheetRun.step,field,sign,h,add_comm]

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

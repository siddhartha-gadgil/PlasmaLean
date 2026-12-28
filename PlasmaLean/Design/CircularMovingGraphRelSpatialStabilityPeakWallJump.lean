/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakCluster

/-! # Using the physical field jump at either observed interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {amp : ℕ → ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {s : Sensors} {C₀ : ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {τ M P' D Z : ℝ} {B : ℝ → Space} {l₀ r₀ : Seed (charges e)}
    {C S : ℝ} {I O : Set Space} {y₀ w : Space} {c₀ : Coordinates}
    {b : ℕ → Space} {z ι : ℕ → ℕ} {G : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {g : SpaceSlots} {α : Fin 6 → ℝ}

variable {pN : 0 ≤ P.A+T*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
    {r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L (Sensors.radial _ pN F hi)
      (Λ n) (k n) h (δ n) (amp n)}
    {u : Realization τ e M P' D Z L a.p P rate B l₀ r₀}


namespace Stability.Peak

open SheetRun Pulse.Retarded.Timelike

variable {U₀ Y₀ : ℝ} {d : Space}


/-- A half-jump bound, separately for both interfaces. Unlike a trace
bound this is unchanged by a common constant magnetic offset. -/
structure Jump (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space)
    (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (U₀ : ℝ) : Prop where
  inner : ∀ q, ‖v.F (movedPoint Ψ i q) - v.G (movedPoint Ψ i q)‖ / 2 ≤ U₀
  outer : ∀ q, ‖v.G (movedPoint Ψ o q) - (H+v.correction.Y) (movedPoint Ψ o q)‖ / 2 ≤ U₀

theorem Jump.nonneg (a : Jump v H i o Ψ U₀) : 0 ≤ U₀ :=
  (div_nonneg (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans (a.inner 0)

theorem jump_of_trace (a : TraceBound v H i o Ψ D) : Jump v H i o Ψ D := by
  constructor
  · intro q
    linarith [(norm_sub_le _ _).trans (add_le_add (a.core q) (a.inside q))]
  intro q
  linarith [(norm_sub_le _ _).trans (add_le_add (a.outside q) (a.vacuum q))]

theorem axial_onto (c₀ : Coordinates) (t : ℝ) : ∃ x, c₀.axial x = t := by
  refine ⟨c₀.O.symm (EuclideanSpace.single 2 t) + c₀.origin,?_⟩
  simp [Coordinates.axial]

theorem step_radius {X Y : Space} (j : ‖X-Y‖ / 2 ≤ U₀)
    (f : ∀ x : Space, B (c₀.axial x) = c₀.O X ∨ B (c₀.axial x) = c₀.O Y)
    (m : Measurable B) : ∃ d : Space, ∀ t, ‖B t - d‖ ≤ U₀ := by
  have l (t) : B t = c₀.O X ∨ B t = c₀.O Y := by
    obtain ⟨x,rfl⟩ := axial_onto c₀ t
    exact f x
  have g := Kinetic.half_jump _ _ _ m l
  refine ⟨(2:ℝ)⁻¹ • (c₀.O X+c₀.O Y),fun t => (g.2 t).trans ?_⟩
  rwa [← map_sub,c₀.O.norm_map]

theorem Jump.radius (j : Jump v H i o Ψ U₀) (ref : SheetRun.Ready r y₀ w I O c₀ u)
    (pat : Pattern i o Ψ y₀ w I O)
    (changed : ¬ ((I = univ ∨ I = ∅) ∧ (O = univ ∨ O = ∅))) :
    ∃ d : Space, ∀ t, ‖B t - d‖ ≤ U₀ := by
  rcases pat with ⟨q,rfl,rfl,rfl⟩|⟨q,rfl,rfl,rfl⟩|flat
  · refine step_radius (c₀:=c₀) (j.inner q) ?_ u.incident.1
    intro x
    rw [ref.magnetic,SheetRun.step]
    split <;> simp
  · refine step_radius (c₀:=c₀) (j.outer q) ?_ u.incident.1
    intro x
    rw [ref.magnetic,SheetRun.step,ite_eq_right (notMem_empty _)]
    split <;> simp [add_comm]
  exact (changed flat).elim

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

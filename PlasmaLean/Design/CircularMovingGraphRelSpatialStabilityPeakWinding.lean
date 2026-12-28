/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakExtract

/-! # Separating the static field strength from the two dynamic prices -/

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

open Pulse.Retarded
open Rel.Transfer.Sensors (shift)

variable {X V₀ : ℝ}

/-- Only the electric part of the freely propagated launch is charged.
In particular a strong stationary magnetic field costs zero here. -/
def LaunchWork (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space) (T V₀ : ℝ) :=
  ∀ᶠ Λ in atTop, ∀ {a : Rel.Kernel.Preparation} {c : ℝ} {x : Rel.Kernel.Zone a c 1}
    {y : Rel.Kernel.Zone a c 0.9} {e d M P₀ R : ℝ} {w : Total} {u₀ : MaxwellGroup.State},
    Initialized v H x y e d M P₀ R Λ w u₀ → ∀ {k : MaxwellGroup.Kernel} {ε : ℝ},
    k.UnitAt ε → ε ≤ 1 → FreeBound k u₀ T V₀

/-- The total trace bound D can depend on the winding. The half-jump
bound U₀ and free electric bound V₀ will be fixed before the winding. -/
structure Winding (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space) (T U₀ V₀ D : ℝ) where
  C₀ : ℝ
  bd : LaunchCap.Bounds v H C₀
  μ : ℝ
  p₁ : ℝ
  p₂ : ℝ
  β : ℝ
  i : CurvedFace
  o : CurvedFace
  U : Set Space
  V : Set Space
  A : Set Space
  W : Set Space
  Ψ : Space ≃ₜ Space
  C₁ : ℝ
  wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁
  mem : MemLp H 2 volume
  cont : Continuous H
  far : Tendsto H (cocompact Space) (𝓝 0)
  trace : TraceBound v H i o Ψ D
  jump : Jump v H i o Ψ U₀
  free : LaunchWork v H T V₀

theorem fixed_winding (bd : LaunchCap.Bounds v H C₀)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pt : 0 < T) (mem : MemLp H 2 volume) (ch : Continuous H)
    (far : Tendsto H (cocompact Space) (𝓝 0)) (trace : TraceBound v H i o Ψ D) :
    ∃ V₀ ≥ 0, Nonempty (Winding v H T D V₀ D) := by
  obtain ⟨B,pb,free⟩ := LaunchCap.wall_free wall pt
  refine ⟨B,pb,⟨⟨_,bd,_,_,_,_,_,_,_,_,_,_,_,_,wall,mem,ch,far,trace,jump_of_trace trace,?_⟩⟩⟩
  filter_upwards [free] with Λ h
  intro _ _ _ _ _ _ _ _ _ _ _ init k ε unit _ t ht x
  exact (h init k ε unit t ht x).1

def cutoff (e : ℝ) (P : Parameters) (P₀ Q U₀ : ℝ) :=
  max 1 (max Q (referenceCap e P.A P₀ U₀ 10 P))

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

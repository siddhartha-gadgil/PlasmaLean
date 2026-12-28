/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancySheetVariation

/-! # Translation bounds for the two actual physical seed pairs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


variable {amp : ℕ → ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Average (Spacetime)
variable {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {s : Sensors} {C₀ : ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
namespace SheetRun
variable {τ M P' D Z : ℝ} {B : ℝ → Space} {l₀ r₀ : Seed (charges e)}
    {C : ℝ} {S : ℝ} {a₀ : Space} {R' T' : ℝ} {I O : Set Space} {y₀ : Space}

open Pulse.Discrepancy.Comparison Column.Change

open Pulse.Discrepancy.Rays
variable {pN : 0 ≤ P.A+T*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
    {r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L (Sensors.radial _ pN F hi)
      (Λ n) (k n) h (δ n) (amp n)}
    {w : Space} {c₀ : Coordinates} {u : Realization τ e M P' D Z L a.p P rate B l₀ r₀}
    {b : ℕ → Space} {z ι : ℕ → ℕ} {G : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {g W₁ : SpaceSlots} {Y : ℝ} {α : Fin 6 → ℝ}


open FrontPair Multiplier

theorem PressureStep.translations
    (q : PressureStep x y l₀ r₀)
    (u : Realization τ e M P' D Z L a.p P (fun i s => α i/s^3) B l₀ r₀)
    (ten : τ ≤ 10) (hc : P.c = c) (hq : P.q = 0.01)
    (cx : (inventory x).Cover M P') (cy : (inventory y).Cover M P')
    (pos : ∀ i, 0 ≤ α i) (pl : 0 ≤ L) (cap : P' ≤ L) (clear : 2*τ < Z) :
    ∃ B ≥ 0, Multiplier.Translations u α B := by
  have pz : 0 < Z := by linarith [u.pt]
  rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine variation u (regular_plasma x e) (regular_plasma y e)
      (shorten (Kato.inventory_exterior cx) ten) (shorten (Kato.inventory_exterior cy) ten)
      (inventory_smooth x) (inventory_smooth y) pos pl cap clear ?_
    filter_upwards [u.left_plasma_to ten hc hq cap cx pz,u.right_plasma_to ten hc hq cap cy]
      with w l r lo hi
    by_cases b : w.2 < 0
    · rw [ite_eq_left b]
      rw [abs_of_neg b] at lo hi
      exact (l (by linarith) (by linarith)).1
    rw [ite_eq_right b]
    rw [abs_of_nonneg (not_lt.mp b)] at lo hi
    exact (r lo hi).1
  refine variation u (regular_plasma y e) (regular_empty e)
    (shorten (Kato.inventory_exterior cy) ten) (Kato.empty_exterior τ P')
    (inventory_smooth y) vacuum_smooth pos pl cap clear ?_
  filter_upwards [u.left_plasma_to ten hc hq cap cy pz,u.right_vacuum] with w l r lo hi
  by_cases b : w.2 < 0
  · rw [ite_eq_left b]
    rw [abs_of_neg b] at lo hi
    exact (l (by linarith) (by linarith)).1
  rw [ite_eq_right b]
  rw [abs_of_nonneg (not_lt.mp b)] at lo hi
  exact (r lo hi).1

end SheetRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

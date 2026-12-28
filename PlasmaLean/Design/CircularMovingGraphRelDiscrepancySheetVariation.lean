/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancySheetBulk
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierInterfaces

/-! # Variation at either pressure sheet for every shorter observation interval -/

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


open FrontPair

theorem shorten {Y : ℝ → Cell} {X : Pulse.Exterior.Profile}
    (a : Kato.Exterior 10 P' Y X) (ten : τ ≤ 10) : Kato.Exterior τ P' Y X :=
  ⟨a.smooth,a.radial,fun i t ht => a.cap i t (Icc_subset_Icc_right ten ht),a.slot⟩

theorem variation
    (u : Realization τ e M P' D Z L a.p P (fun i s => α i/s^3) B l₀ r₀)
    {U₁ U₂ : ℝ → Cell} {X₁ X₂ : Pulse.Exterior.Profile}
    (cl : Multiplier.RegularSeed l₀) (cr : Multiplier.RegularSeed r₀)
    (le : Kato.Exterior τ P' U₁ X₁) (ri : Kato.Exterior τ P' U₂ X₂)
    (sl : Smooth X₁) (sr : Smooth X₂)
    (pos : ∀ i, 0 ≤ α i) (pl : 0 ≤ L) (cap : P' ≤ L) (clear : 2*τ < Z)
    (off : ∀ᵐ z ∂Planar.slab τ, z.1 < |z.2| → |z.2| < Z-z.1 →
      cellsOf L (linePhase u.b u.g) z = (if z.2 < 0 then U₁ else U₂) z.1) :
    ∃ B ≥ 0, Multiplier.Translations u α B := by
  have sides := Kato.both u clear pos pl cap le ri off
  have costs := FrontPair.transfer u u.pt.le sides sl sr
  obtain ⟨_,b,_,q⟩ := Multiplier.realized u α pos (fun _ _ _ => rfl) cl cr
    (fun i R => (costs i R).1)
  exact ⟨_,mul_nonneg (mul_nonneg Variation.factor_pos.le Variation.slope_pos.le) b,q⟩

end SheetRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancySheetIdentify
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformSheet

/-! # Strong convergence on every interior patch at a physical pressure jump -/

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


theorem Ready.observe (ref : Ready r y₀ w I O c₀ u)
    (bd : LaunchCap.Bounds v H C₀) (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pt : 0 < T) (ql : Q < L) (sg : Pulse.Sample.Singular L rate)
    (large : Tendsto Λ atTop atTop) (pl : ∀ n, 0 < Λ n)
    (unit : ∀ n, (k n).UnitAt (ε n)) (lim : Tendsto ε atTop (𝓝 0))
    (small : ∀ n, 0 < δ n) (dl : Tendsto δ atTop (𝓝 0))
    (mem : MemLp H 2 volume) (ch : ContinuousAt H y₀)
    (arrival : Tendsto (reference (Λ ∘ z) (b ∘ z)) atTop (𝓝 y₀))
    (sample : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L C b (Sensors.radial _ pN F hi) P G z g)
    (left : FixedSide (Λ ∘ z) (b ∘ z) (PhaseData.core v.R v.z) I)
    (right : FixedSide (Λ ∘ z) (b ∘ z) (PhaseData.core v.S v.w) O)
    (initial : ∀ a J, Tendsto (fun n => ∫ w in ball a J ×ˢ univ,
      ‖(r (z n)).w (PlanarCap.shifted (b (z n)) w) - particles x y 1 I O w‖^2 ∂ν)
        atTop (𝓝 0))
    (time : τ < S)
    (wave : ∀ b' R', ∃ V : MaxwellGroup.State,
      (∀ᵐ y, y ∈ ball b' (R'+1+τ) → V y = launchProfile v H y₀ I O y) ∧
      Pulse.Response (fun n => (r n).pos.le) k (fun n => prefixHistory (r n).le (r n).u)
        b z b' R' τ V (Pulse.sourceMoment masses (charges e) L g))
    (pos : ∀ i, 0 ≤ α i) (law : rate = fun i s => α i/s^3) (fl : L ≤ F)
    (length : 2*τ+2 ≤ Z)
    (dyn : Pulse.LocalDynamics (Sensors.radial _ pN F hi) a.p P masses (charges e) rate S L g
      (particles x y 1 I O) (launchProfile v H y₀ I O) (fun _ => H y₀))
    (pair : PressureStep x y l₀ r₀)
    (ten : τ ≤ 10) (hc : P.c = c) (hq : P.q = 0.01)
    (cx : (inventory x).Cover M P') (cy : (inventory y).Cover M P')
    (pl' : 0 ≤ L) (cap : P' ≤ L) :
    ∃ ι, StrictMono ι ∧ Bulk r c₀ u G b z ι := by
  obtain ⟨ι,W₁,Y,sel⟩ := ref.family bd wall pt ql sg large pl unit lim small mem ch arrival
    sample left right initial time wave
  exact ⟨ι,sel.mono,sel.identify ref pos law fl small dl length time sample initial dyn
    pair ten hc hq cx cy pl' cap⟩

end SheetRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

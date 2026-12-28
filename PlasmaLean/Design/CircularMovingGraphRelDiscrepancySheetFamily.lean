/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLaunchBudget
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyCommonPatch
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyFieldRun

/-! # Uniform observations and sheet discrepancy from the same winding run -/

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

variable {w : Space} {c₀ : Coordinates}
    {r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n)}
    {p₁' : Inventory x} {p₂' : Inventory y}


open Pulse.Discrepancy.Rays

def signal (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n))
    (b : ℕ → Space) (z : ℕ → ℕ) :=
  observed k (fun n => (r n).pos.le) (fun n => prefixHistory (r n).le (r n).u)
    (fun n => (r n).D) b z

/-- Density extraction and the strong local field windows on the same subsequence. -/
structure Selected (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n))
    (y₀ : Space) (I O : Set Space) (c₀ : Coordinates)
    (u : Realization τ e M P' D Z L a.p P rate B l₀ r₀)
    (S C : ℝ) (b : ℕ → Space) (z : ℕ → ℕ) (F : Fin 6 → ℕ → Spacetime → Space → ℝ)
    (g : SpaceSlots) (ι : ℕ → ℕ) (W : SpaceSlots) (Y : ℝ) : Prop where
  mono : StrictMono ι
  bound : ∀ i, Pulse.LimitBox (|C|+|s.v.M|+|u.C|) (W i)
  off : ∀ i x v, v ∉ closedBall 0 L → W i x v = 0
  dom : ∀ i, ∀ᵐ y ∂Pulse.Discrepancy.phase S L,
    |g i y.1 y.2-c₀.phase u i y.1 y.2| ≤ W i y.1 y.2
  weak : ∀ i, Weak (Pulse.Discrepancy.phase S L)
    (fun n y => |aligned (fun n => (r n).time) F b z i (ι n) y.1 y.2 -
      c₀.phase u i y.1 y.2|) (Function.uncurry (W i))
  nonneg : 0 ≤ Y
  family : Common.Family c₀ u g W (launchProfile v H y₀ I O) (fun _ => H y₀) Y (signal r b z)

variable {u : Realization τ e M P' D Z L a.p P rate B l₀ r₀}
    {b : ℕ → Space} {z : ℕ → ℕ} {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : SpaceSlots}

theorem Ready.family (ref : Ready r y₀ w I O c₀ u)
    (bd : LaunchCap.Bounds v H C₀) (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pt : 0 < T) (ql : Q < L) (sg : Pulse.Sample.Singular L rate)
    (large : Tendsto Λ atTop atTop) (pl : ∀ n, 0 < Λ n)
    (unit : ∀ n, (k n).UnitAt (ε n)) (lim : Tendsto ε atTop (𝓝 0))
    (small : ∀ n, 0 < δ n)
    (mem : MemLp H 2 volume) (ch : ContinuousAt H y₀)
    (arrival : Tendsto (reference (Λ ∘ z) (b ∘ z)) atTop (𝓝 y₀))
    (sample : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L C b s P F z g)
    (left : FixedSide (Λ ∘ z) (b ∘ z) (PhaseData.core v.R v.z) I)
    (right : FixedSide (Λ ∘ z) (b ∘ z) (PhaseData.core v.S v.w) O)
    (initial : ∀ a J, Tendsto (fun n => ∫ w in ball a J ×ˢ univ,
      ‖(r (z n)).w (PlanarCap.shifted (b (z n)) w) - particles x y 1 I O w‖^2 ∂ν)
        atTop (𝓝 0))
    (time : τ < S)
    (wave : ∀ b' R', ∃ V : MaxwellGroup.State,
      (∀ᵐ y, y ∈ ball b' (R'+1+τ) → V y = launchProfile v H y₀ I O y) ∧
      Pulse.Response (fun n => (r n).pos.le) k (fun n => prefixHistory (r n).le (r n).u)
        b z b' R' τ V (Pulse.sourceMoment masses (charges e) L g)) :
    ∃ ι W Y, Selected r y₀ I O c₀ u S C b z F g ι W Y := by
  obtain ⟨ι,mono,m,j,applyWave⟩ := extract large pl unit lim small sample left right initial ref.clear
  obtain ⟨Y,nonneg,observe⟩ := StoppedRun.bounded_limit r bd wall pt ql sg large unit small sample
  refine ⟨ι,m,Y,mono,fun i => (j i).1,fun i => (j i).2.1,fun i => (j i).2.2.1,
    fun i => (j i).2.2.2,nonneg,?_⟩
  intro a₀ R'
  obtain ⟨V,launch,resp⟩ := wave a₀ R'
  have bg := Background.translated (Λ := Λ ∘ z)
    (k := k ∘ z) (ε := ε ∘ z) (D:=fun n => (r (z n)).D)
    mem (large.comp sample.mono.tendsto_atTop) arrival ch (fun n => unit (z n))
    (lim.comp sample.mono.tendsto_atTop) (fun n => (r (z n)).background) a₀ R' τ
  obtain ⟨J,int,mat,E,me,ie,field,conv,bound⟩ := observe time bg resp
  exact ⟨E,⟨V,J,⟨launch,int,mat⟩,field⟩,me,ie,bound,conv,
    applyWave τ ⟨u.pt.le,time⟩ le_rfl a₀ R' V J E launch resp mat me field⟩

end SheetRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

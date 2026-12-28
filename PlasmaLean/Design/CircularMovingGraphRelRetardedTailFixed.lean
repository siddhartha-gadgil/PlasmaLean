/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailSurvival

/-! # Survival through the prescribed time at fixed device and vanishing regularization -/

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
      (Λ n) (k n) h (δ n)}
    {u : Realization τ e M P' D Z L a.p P rate B l₀ r₀}

open SheetRun

open Pulse.Retarded Pulse.Retarded.Tail


theorem Prior.survives {X : ℝ} (prior : Prior v H x y e T p P P₀ R N Q L s h C₀ X)
    (px : 0 ≤ X) (slack : Q + T*(‖charges e‖ * X) < L)
    (bd : LaunchCap.Bounds v H C₀) (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pt : 0 < T) (ql : Q < L) (sg : Pulse.Sample.Singular L rate)
    (unit : ∀ n, (k n).UnitAt (ε n)) (lim : Tendsto ε atTop (𝓝 0))
    (thin : ∀ n, ε n ≤ 1) (small : ∀ n, 0 < δ n) (dl : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ Λ : ℝ in atTop, ∀ᶠ n in atTop,
      ∀ r : StoppedRun v H x y e T p P P₀ R N Q L s Λ (k n) h (δ n), r.time = T := by
  by_contra! bad
  have e₁ (m : ℕ) : ∃ Λ > (m : ℝ), ∃ n ≥ m,
      ∃ r : StoppedRun v H x y e T p P P₀ R N Q L s Λ (k n) h (δ n), r.time ≠ T := by
    obtain ⟨Λ,z,g⟩ := (bad.and_eventually (eventually_gt_atTop (m:ℝ))).exists
    obtain ⟨n,f,i⟩ := (z.and_eventually (eventually_ge_atTop m)).exists
    exact ⟨Λ,g,n,i,f⟩
  choose Λ pl n hn r fail using e₁
  have large : Tendsto Λ atTop atTop := tendsto_atTop_mono (fun j => (pl j).le)
    tendsto_natCast_atTop_atTop
  have m : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  obtain ⟨j,l,_⟩ := (prior.full px slack bd wall pt ql sg (amp:=fun _ => 0) (Λ:=Λ) (k:=k ∘ n) (δ:=δ ∘ n)
    (ε:=ε ∘ n) r large (fun j => lt_of_le_of_lt (Nat.cast_nonneg j) (pl j))
    (fun _ => unit _) (lim.comp m) (fun _ => thin _) (fun _ => small _) (dl.comp m) tendsto_const_nhds).exists
  exact fail j l

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

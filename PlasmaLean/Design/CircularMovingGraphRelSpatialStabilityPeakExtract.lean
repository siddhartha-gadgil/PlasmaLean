/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSides

/-! # Resolution at arbitrary centers for the complete family of stopped runs -/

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


theorem sees_extract (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L
      (Sensors.radial _ pN F hi) (Λ n) (k n) h (δ n) (amp n))
    (bd : LaunchCap.Bounds v H C₀) (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pt : 0 < T) (ql : Q < L) (large : Tendsto Λ atTop atTop) (pl : ∀ n, 0 < Λ n)
    (unit : ∀ n, (k n).UnitAt (ε n)) (lim : Tendsto ε atTop (𝓝 0))
    (small : ∀ n, 0 < δ n) (dl : Tendsto δ atTop (𝓝 0))
    (decay : Tendsto amp atTop (𝓝 0))
    (mem : MemLp H 2 volume) (ch : Continuous H)
    (pos : ∀ i, 0 ≤ α i) (law : rate = fun i s => α i/s^3) (fl : L ≤ F)
    (s₀ : Settings (Sensors.radial _ pN F hi) P M P' L c)
    (cx : (inventory x).Cover M P') (cy : (inventory y).Cover M P')
    (short : τ ∈ Ioo 0 S) (ten : τ ≤ 10) (cap : referenceCap e M P' D 10 P ≤ L)
    (hm : 0 < M) (hp : max 215000 Transfer.Sensors.reach ≤ P')
    (trace : TraceBound v H i o Ψ D)
    (far : Tendsto H (cocompact Space) (𝓝 0))
    (thin : ∀ n, ε n ≤ 1)
    (reach : ∀ s < S, ∀ᶠ n in atTop, s ≤ (r n).time)
    (jump : Jump v H i o Ψ U₀) {K' : ℝ}
    (price : referenceCap e M P' U₀ 10 P ≤ K') (lm : K' ≤ L) (b : ℕ → Space) :
    sees r b τ K' (fieldPrice e M P' U₀ P) := by
  obtain ⟨ct,pr,sg⟩ := cube_rates pos law L
  have l := (referenceCap_pos ..).trans_le cap
  obtain ⟨G,z,g,I,O,Y₀,H₀,sample,left,right,choice,dyn,initial,wave⟩ :=
    StoppedRun.clear_blowup mem ch far sg dl decay wall large pl lim bd r unit thin ct pr small l
      (short.1.trans short.2) reach b
  exact sees_sides bd wall pt ql large pl unit lim small dl mem ch pos law fl
    s₀ cx cy short ten cap sample left right initial hm hp trace far choice dyn wave jump price lm

theorem stopped_resolved (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L
      (Sensors.radial _ pN F hi) (Λ n) (k n) h (δ n) (amp n))
    (bd : LaunchCap.Bounds v H C₀) (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pt : 0 < T) (ql : Q < L) (large : Tendsto Λ atTop atTop) (pl : ∀ n, 0 < Λ n)
    (unit : ∀ n, (k n).UnitAt (ε n)) (lim : Tendsto ε atTop (𝓝 0))
    (small : ∀ n, 0 < δ n) (dl : Tendsto δ atTop (𝓝 0))
    (decay : Tendsto amp atTop (𝓝 0))
    (mem : MemLp H 2 volume) (ch : Continuous H)
    (pos : ∀ i, 0 ≤ α i) (law : rate = fun i s => α i/s^3) (fl : L ≤ F)
    (s₀ : Settings (Sensors.radial _ pN F hi) P M P' L c)
    (cx : (inventory x).Cover M P') (cy : (inventory y).Cover M P')
    (short : τ ∈ Ioo 0 S) (ten : τ ≤ 10) (cap : referenceCap e M P' D 10 P ≤ L)
    (hm : 0 < M) (hp : max 215000 Transfer.Sensors.reach ≤ P')
    (trace : TraceBound v H i o Ψ D)
    (far : Tendsto H (cocompact Space) (𝓝 0))
    (thin : ∀ n, ε n ≤ 1)
    (reach : ∀ s < S, ∀ᶠ n in atTop, s ≤ (r n).time)
    (jump : Jump v H i o Ψ U₀) {K' : ℝ}
    (price : referenceCap e M P' U₀ 10 P ≤ K') (lm : K' ≤ L) :
    Pulse.Retarded.Timelike.Resolved (fun n => E (k n) (r n).pos.le (prefixHistory (r n).le (r n).u))
      (fun n => Species.B (k n) (r n).pos.le (r n).D (prefixHistory (r n).le (r n).u))
      (fun n => (r n).f) τ K' (fieldPrice e M P' U₀ P) := by
  intro φ mono b
  have t := mono.tendsto_atTop
  exact sees_extract (fun n => r (φ n)) bd wall pt ql (large.comp t) (fun n => pl (φ n))
    (fun n => unit (φ n)) (lim.comp t) (fun n => small (φ n)) (dl.comp t) (decay.comp t)
    mem ch pos law fl s₀ cx cy short ten cap hm hp trace far (fun n => thin (φ n))
    (fun s hs => t.eventually (reach _ hs)) jump price lm b

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

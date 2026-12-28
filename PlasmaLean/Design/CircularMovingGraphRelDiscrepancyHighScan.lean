/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyHighExtract
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailPolarHigh

/-! # Uniform smallness of the high momentum contribution before the limit stop -/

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

open SheetRun

open Pulse.Retarded Pulse.Retarded.Tail

theorem StoppedRun.high_scan (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L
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
    {Pcut : ℝ} (pa : referenceCap e M P' D 10 P ≤ Pcut) (η : ℝ) (pe : 0 < η) :
    ∀ᶠ n in atTop, ∀ y : Space, ∀ᵐ t ∂volume.restrict (Icc 0 τ),
      scan Pcut (r n).f (doubled (k n) y) t ≤ η := by
  by_contra! bad
  obtain ⟨φ,mono,excess⟩ := extraction_of_frequently_atTop bad
  choose b fail using excess
  have m := mono.tendsto_atTop
  obtain ⟨G,z,g,sample,ι,strict,high⟩ := StoppedRun.high_extract
    (amp:=amp ∘ φ) (Λ:=Λ ∘ φ) (δ:=δ ∘ φ) (k:=k ∘ φ) (ε:=ε ∘ φ) (fun n => r (φ n))
    bd wall pt ql (large.comp m) (fun n => pl _) (fun n => unit _) (lim.comp m)
    (fun n => small _) (dl.comp m) (decay.comp m) mem ch pos law fl s₀ cx cy short ten cap hm hp trace
    far (fun n => thin _) (fun s hs => m.eventually (reach s hs)) b 3
  have ok := Tail.high_scan (k:=k ∘ φ) (δ:=ε ∘ φ) sample short.2 strict
    (high _ pa).ball (fun n => unit _) (lim.comp m) η pe
  obtain ⟨n,t⟩ := ok.exists
  obtain ⟨t',u,w⟩ := ((fail (z (ι n))).and_eventually t).exists
  exact u.not_ge (w _ (by rw [sub_self,norm_zero]; norm_num))

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

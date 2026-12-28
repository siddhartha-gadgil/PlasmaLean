/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityLayers

/-! # Local stability on subregions with a controlled boundary layer -/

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

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}


/-- The kinetic and electromagnetic packing estimates apply to
arbitrary measurable subregions of a single profile. The only
geometric cost in addition to their volume is the seam layer. -/
theorem subregion {C : ℝ} (bd : LaunchCap.Bounds v H C)
    (ref : ReferenceCell a s P 10 L Y V') (e N : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Λ tol P₀ R Q A : ℝ} {rate : Fin 6 → ℝ → ℝ}
      {pt : (0:ℝ) ≤ 10} (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
      {Z : Set Space}, 0 < Λ → 0 ≤ A → MeasurableSet Z → Z ⊆ scaledOuter v Λ →
      (∀ b ∈ Z, b ∉ cthickening 13 (frontier (scaledInner v Λ)) →
        b ∉ cthickening 13 (frontier (scaledOuter v Λ)) → Bounded r Y b 1 A) →
      Squared r Y Z (packing Z * A +
        packing (cthickening 14 (seam (scaledInner v Λ) (scaledOuter v Λ) Z))*B) := by
  obtain ⟨B,pb,h⟩ := field_cap (x:=x) (y:=y) bd s e L
  obtain ⟨M,_,g⟩ := phase_cap (x:=x) (y:=y) (v:=v) (H:=H) (e:=e) ref N
  let K := max B (volume.real (ball (0:Space) 1) * M)
  have pk : 0 ≤ K := le_max_of_le_left pb
  refine ⟨K,pk,?_⟩
  intro Λ tol P₀ R Q A rate pt r Z pl pa mz sub w
  let E := seam (scaledInner v Λ) (scaledOuter v Λ) Z
  have bo : Bornology.IsBounded (scaledOuter v Λ) :=
    (Dilation.scale_compact pl v.dom.co).isBounded.subset subset_closure
  have be : Bornology.IsBounded E := seam_bounded (preimage_mono v.dom.nested) sub bo
  have fd : volume Z ≠ ⊤ := (bo.subset sub).measure_lt_top.ne
  have a (b) (hb : b ∈ Z \ cthickening 13 E) :
      ball b 1 ⊆ Z ∧ Bounded r Y b 1 A := by
    have ex := hb.2
    unfold E at ex
    rw [seam,cthickening_union,cthickening_union,Set.mem_union,Set.mem_union,
      not_or,not_or] at ex
    exact ⟨fun z hz => (CompleteRun.same_side ex.2 z
      (ball_subset_ball (by norm_num : (1:ℝ) ≤ 12) hz)).mpr hb.1,w b hb.1 ex.1.1 ex.1.2⟩
  obtain ⟨F,hf⟩ := pack fd (fun b hb => (a b hb).1)
  obtain ⟨G,hg⟩ := barrier_pack be
  have i : cthickening 13 E ⊆ cthickening 14 E := cthickening_mono (by norm_num) _
  exact summed hf hg mz fd isClosed_cthickening.measurableSet i pa pk
    (fun b hb => (a b (hf.inside hb)).2)
    (fun b t ht => (h r b t ht).trans (le_max_left ..)) (g r) (le_max_right ..)

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

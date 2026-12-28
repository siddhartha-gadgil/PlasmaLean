/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySummed
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityGeometry

/-! # Stability through both sides of a current sheet -/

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

open MeteredRun PhaseData

theorem region {C : ℝ} (bd : LaunchCap.Bounds v H C)
    (ref : ReferenceCell a s P 10 L Y V') (e N : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Λ tol P₀ R Q A : ℝ} {rate : Fin 6 → ℝ → ℝ}
      {pt : (0:ℝ) ≤ 10} (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
      {D : Set Space}, 0 < Λ → 0 ≤ A → MeasurableSet D → D ⊆ scaledOuter v Λ →
      (∀ b ∈ D \ collar v Λ 13, ball b 1 ⊆ D ∧ Bounded r Y b 1 A) →
      Squared r Y D (packing (scaledOuter v Λ) * A + packing (collar v Λ 14) * B) := by
  obtain ⟨B,pb,h⟩ := field_cap (x:=x) (y:=y) bd s e L
  obtain ⟨M,_,g⟩ := phase_cap (x:=x) (y:=y) (v:=v) (H:=H) (e:=e) ref N
  let K := max B (volume.real (ball (0:Space) 1) * M)
  have pk : 0 ≤ K := le_max_of_le_left pb
  refine ⟨K,pk,?_⟩
  intro Λ tol P₀ R Q A rate pt r D pl pa md sub z
  have fo : volume (scaledOuter v Λ) ≠ ⊤ :=
    (measure_lt_top_mono subset_closure (Dilation.scale_compact pl v.dom.co).measure_lt_top).ne
  have fd : volume D ≠ ⊤ := ne_top_of_le_ne_top fo (measure_mono sub)
  obtain ⟨F,hf⟩ := pack fd (fun b hb => (z b hb).1)
  obtain ⟨G,hg⟩ := sheet_pack v pl
  have am : packing D ≤ packing (scaledOuter v Λ) :=
    div_le_div_of_nonneg_right (measureReal_mono sub fo) ENNReal.toReal_nonneg
  have i : collar v Λ 13 ⊆ collar v Λ 14 := cthickening_mono (by norm_num) _
  exact (summed hf hg md fd (collar_compact v pl 13).measurableSet i pa pk
    (fun b hb => (z b (hf.inside hb)).2)
    (fun b t ht => (h r b t ht).trans (le_max_left ..)) (g r) (le_max_right ..)).mono
    (add_le_add (mul_le_mul_of_nonneg_right am pa) le_rfl)

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

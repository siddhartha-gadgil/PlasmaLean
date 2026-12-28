/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityVariationSI

/-! # A single physical error estimate on both sides of a pressure jump -/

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


theorem variation_both {C : ℝ} (bd : LaunchCap.Bounds v H C)
    (cfg : Settings s P M P' L c) (h : Column.Shared x y M P')
    (e N : ℝ) {J C₀ : ℝ} (pJ : 0 ≤ J) (pC : 0 ≤ C₀) (p : 0 < δ) :
    ∃ σ M₀ : ℝ, 0 < σ ∧ 0 ≤ M₀ ∧ ∀ {Λ tol P₀ R Q : ℝ} {rate : Fin 6 → ℝ → ℝ}
      {pt : (0:ℝ) ≤ 10} (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
      {f : ℝ → Space → Cell}, Traced r f → 0 ≤ P.A+10*N → Continuous H → Sample.Singular L rate →
      15 ≤ Λ → tol ∈ Icc (0:ℝ) σ → Pair r (J*tol^2) → Varies v x y f C₀ Λ δ M₀ := by
  obtain ⟨ca,ta⟩ := tube_of_regular (regular_core v.dom.inner v.dom.ci)
  have k := add_nonneg pC ta.nonneg
  obtain ⟨σ₁,M₁,p₁,h₁,g₁⟩ := variation (x:=x) (y:=y) bd (cfg.ref h.inner le_rfl) e N pJ k p
  obtain ⟨σ₂,M₂,p₂,h₂,g₂⟩ := variation (x:=x) (y:=y) bd (cfg.ref h.outer le_rfl) e N pJ k p
  refine ⟨min σ₁ σ₂,SI.light*M₁+SI.light*M₂,lt_min p₁ p₂,
    add_nonneg (mul_nonneg Spatial.light_pos.le h₁) (mul_nonneg Spatial.light_pos.le h₂),?_⟩
  intro Λ tol P₀ R Q rate pt r f tr pm ch sg pl lt pair S ms sub tube t ht i
  have l : 0 < Λ := by linarith
  have w : 0 < SI.light*Λ := mul_pos Spatial.light_pos l
  have fd : volume (Dilation.back (SI.light*Λ) ⁻¹' S) ≠ ⊤ :=
    (measure_lt_top_mono ((preimage_mono sub).trans subset_closure)
      (Dilation.scale_compact w v.dom.co).measure_lt_top).ne
  have a := v.dom.oi.measurableSet
  have i₁ := g₁ r tr pm ch sg pl ⟨lt.1,lt.2.trans (min_le_left ..)⟩
    (ms.inter a) (inter_subset_left.trans sub) (tube.inter ta)
    (fun b hb u w => (pair b u w).1 hb.2) t ht
  have i₂ := g₂ r tr pm ch sg pl ⟨lt.1,lt.2.trans (min_le_right ..)⟩
    (ms.diff a) (sdiff_subset.trans sub) (tube.diff ta)
    (fun b hb u w => (pair b u w).2 hb.2 (sub hb.1)) t ht
  exact gap_union (A:=scaledInner v (SI.light*Λ)) i fd
    (vary_si (ms.inter a) i₁ (fun z hz => (gap_values z).1 hz.2))
    (vary_si (ms.diff a) i₂ (fun z hz => (gap_values z).2.1 hz.2 (sub hz.1)))
    (a.preimage (by unfold Dilation.back; fun_prop))

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

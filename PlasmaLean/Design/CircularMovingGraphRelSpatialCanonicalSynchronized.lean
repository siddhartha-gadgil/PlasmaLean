/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialCanonicalHistory

/-! # Canonical representatives on an existing quantified family -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse Pulse.Spatial Cuts

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {P₀ R N Q L ε Λ : ℝ} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ} {s : Sensors} {u : ℝ → Space → Cell}

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₀ C₁ : ℝ}

/-- Choose one uniform ceiling for the canonical representatives. Every
metered trajectory at every previous ceiling admits the transfer, without
any additional hypothesis on the observer. -/
theorem CanonicalTransfer.eventually (b : LaunchCap.Bounds v H C₀)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (mh : Measurable H) (pl : Q < L) (h : ∀ i, Measurable (rate i))
    (sg : ∀ d, Sample.Singular d rate) (P : Parameters) (N : ℝ)
    (pm : 0 ≤ P.A+10*N) (he : 0 < ε) (hc : P.c = c) (hq : P.q = 0.01)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9) :
    ∃ C : ℝ, ∀ᶠ Λ : ℝ in atTop, ∀ {P₀ R : ℝ} {s : Sensors} {Z : Set Space},
      CanonicalTransfer v H x y ε P P₀ R N Q L s rate Z C Λ := by
  obtain ⟨C,k⟩ := CompleteRun.canonical_operation b wall mh pl h sg P N pm he hc hq x y
  refine ⟨C,?_⟩
  filter_upwards [k] with Λ rep P₀ R s Z D e
  obtain ⟨σ,cert,hE,hB,valid⟩ := rep e.run e.cells e.traces _ _ Z 13 e.clear
  exact ⟨⟨e.run,e.cells,e.traces,e.clear,σ,cert,valid⟩,⟨hE,hB⟩,rfl,rfl⟩

/-- Retain the original geometry, bounds, coefficients, and measurement
plan of any existing calibrated family. The additional ceiling concerns only
the new SI representatives. Apply `CanonicalTransfer.preserve` to transport
any fixed previous observation with all histories unchanged. -/
theorem CanonicalTransfer.synchronized {B : Set Space} {lo hi D : ℝ}
    (b : LaunchCap.Bounds v H C₀) (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (mh : Measurable H) (pl : Q < L) (α : Fin 6 → ℝ) (pos : ∀ i, 0 ≤ α i)
    (pm : 0 ≤ P.A+10*N) (he : 0 < ε) (hc : P.c = c) (hq : P.q = 0.01)
    (old : ∀ F ≥ L, ∀ hF : Rel.Collision.A+7000 ≤ F,
      ∀ᶠ Λ : ℝ in atTop, MeasuredAt v H x y ε P P₀ R N Q L
        (Sensors.radial _ pm F hF) (fun i s => α i/s^3) W B lo hi D Λ) :
    ∃ C, ∀ F ≥ L, ∀ hF : Rel.Collision.A+7000 ≤ F,
      ∀ᶠ Λ : ℝ in atTop,
        MeasuredAt v H x y ε P P₀ R N Q L (Sensors.radial _ pm F hF)
          (fun i s => α i/s^3) W B lo hi D Λ ∧
        CanonicalTransfer v H x y ε P P₀ R N Q L (Sensors.radial _ pm F hF)
          (fun i s => α i/s^3) W C Λ := by
  let rate (i : Fin 6) (v : ℝ) := α i / v^3
  have meas (i) : Measurable (rate i) := by unfold rate; fun_prop
  have sg (D : ℝ) := (SheetRun.cube_rates pos (show rate = _ from rfl) D).2.2
  obtain ⟨C,u⟩ := CanonicalTransfer.eventually b wall mh pl meas sg P N pm he hc hq x y
  refine ⟨C,fun F fl hF => ?_⟩
  filter_upwards [old F fl hF,u] with Λ m tr
  exact ⟨m,tr⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

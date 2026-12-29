/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyFlow
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorHomologyUniform

/-! # Uniform material realizations of the homologous shell equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

variable {D E W : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t k T τ L : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space} {φ : Space → ℝ}

variable {Z : ℝ → ℝ → Profile MHD.Index}

theorem EquilibriumLimit.mono (h : EquilibriumLimit φ B Z T) (e : τ ≤ T) :
    EquilibriumLimit φ B Z τ := by
  intro ε p
  obtain ⟨δ,q,b⟩ := h ε p
  exact ⟨δ,q,fun k hk i u hu t ht => b k hk i u hu t (Icc_subset_Icc (neg_le_neg e) e ht)⟩

/-- Before imposing the inner pressure jump the material construction
works for every adiabatic exponent covered by the Eulerian theory. -/
theorem uniform_run (d : Drift.Cut φ D E) (o : IsOpen (E \ closure D))
    (s : Side (E \ closure D) B) (gas : MHD.Gas μ p ρ γ) (L : ℝ) (pL : 0 < L) :
    ∃ τ > (0:ℝ), ∃ Z : ℝ → ℝ → Profile MHD.Index, ∃ P : ℝ → ℝ → Space ≃ₜ Space,
      (∀ k ∈ Icc (-L) L, Run φ k (Icc 0 τ) B (P k) (Z k) ∧
        ∀ t ∈ Icc 0 τ, Balance (Drift.testing φ) B (P k) μ p ρ γ t) ∧
      EquilibriumLimit φ B Z τ ∧ ∀ k, ∀ t ∈ Icc (-τ) τ, ContDiff ℝ 4 (Z k t) := by
  obtain ⟨T,q,C,c,Z,f,e,g⟩ := uniform_layer L pL gas d.smooth d.compact o s d.shell_band
  obtain ⟨τ,b,h⟩ := uniform_flow (B := B) (μ := μ) (p := p) (ρ := ρ) (γ := γ) d q pL c
  have w (k : ℝ) (hk : k ∈ Icc (-L) L) :=
    h k hk (f k hk).1 (f k hk).2.1 (f k hk).2.2
  choose! P r j using w
  have u := b.2.trans (half_lt_self q).le
  exact ⟨τ,b.1,Z,P,fun k hk => ⟨r k hk,j k hk⟩,e.mono u,
    fun k t ht => g k t (Icc_subset_Icc (neg_le_neg u) u ht)⟩

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

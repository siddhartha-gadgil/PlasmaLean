/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancySpatial
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyFieldNorm
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLaunch

/-! # Two successive limits of the measured kinetic comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
open Average (Spacetime)

namespace Discrepancy

namespace Comparison

open Sample Transport

open Column Column.Sheet Column.Change Rel.Transfer Rel.Kernel Rel.Kernel.Local.Reaction Planar
open Column.Change.WeakSpin

variable {T e B P N Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (c : Coordinates) (r : Realization T e B P N Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}
    {S A C R ε K : ℝ} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total} {a : ℕ → Space}
    {s : Sensors} {g : Fin 6 → Spacetime → Space → ℝ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z ι : ℕ → ℕ}
    {M : Fin 6 → XP → ℝ} {δ : ℕ → ℝ}
    {D : Set Space} {φ χ : Weight} {ψ : Spacetime → ℝ} {W : Fin 6 → ℝ → ℝ}
    {U : Spacetime → Values} {V : ℕ → Spacetime → Values} {F₀ : ℕ → Profile}

open Translate
variable {ρ Y : ℝ} {α : Fin 6 → ℝ} {b : ScalePath} {X : ℕ → Weight}

theorem residual_all (law : ∀ i s, 0 < s → angle i s = α i/s^3)
    (w : RingTest A D ρ R φ)
    (h : c.CompactLaw r Q (D ×ˢ band ρ R) α b X) (a : A ≤ T)
    (u : Measurable U) (g : ∀ᵐ x ∂volume.restrict (sectionSet A D), fieldGap c r U x ≤ Y) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ n,
      (∀ i, Integrable (spatialPrice c r φ U b n i) (zone A D R)) ∧
      residualCost (zone A D R) φ (c.source Q) (generator masses (charges e) angle U (X n)) ≤
        spatialCost c r (zone A D R) φ U b n + err n := by
  choose err t l using residual_species c r law w h a u g
  refine ⟨fun n => ∑ i, err i n,?_,fun n => ⟨fun i => (l i n).1,?_⟩⟩
  · simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => t i)
  rw [w.residual,residualCost,spatialCost,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (l i n).2

variable (p : Prefix c r S A C R D τ f a s F z ι g Q K δ V U F₀ M)
include p

/-- At each positive tolerance one may require the spatial smoothing
width to be arbitrarily small. There is no assertion that the integrals
of the gradient converge, or that the limiting field is continuous. -/
theorem Prefix.second (law : ∀ i s, 0 < s → angle i s = α i/s^3)
    (w : RingTest A D ρ R φ) (env : Envelope A D R ε φ ψ W)
    (h : c.CompactLaw r Q (D ×ˢ band ρ R) α b X)
    (u : Measurable U) (bd : ∀ᵐ x ∂volume.restrict (sectionSet A D), ‖U x‖ ≤ Y)
    {j : ℕ → ℝ} (init : Tendsto j atTop (𝓝 0))
    (lim : ∀ k, Tendsto (fun n => launch φ (X k) (F₀ n)) atTop (𝓝 (j k)))
    {tol : ℝ} (pt : 0 < tol) :
    ∀ᶠ k in atTop,
      (∀ i, Integrable (spatialPrice c r φ U b k i) (zone A D R)) ∧
      0 ≤ form (zone A D L) (adjointLimit masses (charges e) angle U φ) M +
        (K * form (zone A D L) (probe ψ W) M + spatialCost c r (zone A D R) φ U b k) + tol := by
  have ga := gap_ae c r p.target w.probe.closed.measurableSet bd
  obtain ⟨err,t,e₁⟩ := residual_all c r law w h p.target u ga
  have m := profile_zero c r w p.dynamics bd h p.target
  have small := (init.add t).add m
  rw [add_zero,add_zero] at small
  filter_upwards [small.eventually (gt_mem_nhds pt)] with k hk
  obtain ⟨J,o,z⟩ := h.support
  have d (i) : HasCompactSupport (X k i) :=
    HasCompactSupport.of_support_subset_isCompact o ((subset_tsupport _).trans (z k i))
  have v := p.fixed c r env (fun i => (h.regular k i).of_le (by simp)) d (lim k)
  refine ⟨(e₁ k).1,?_⟩
  linarith only [v,(e₁ k).2,hk]

end Comparison

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

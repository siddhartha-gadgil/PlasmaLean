/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockRepresent

/-! # Interior approximations fixed on the current support -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


/-- A measured cut carrying every nonzero current. This is the outer
observation domain for constructing paths across all tested labels. -/
structure Window (D W A : Set Space) (J : ℝ → Space → Space) : Prop where
  reg : Regular D
  sub : D ⊆ W
  compact : IsCompact A
  interior : A ⊆ D
  off : ∀ t ∈ I, ∀ᵐ x ∂volume, x ∉ A → J t x = 0

structure Cutoff (D A : Set Space) (χ : ℕ → Space → ℝ) : Prop where
  smooth : ∀ n, ContDiff ℝ ∞ (χ n)
  support : ∀ n, tsupport (χ n) ⊆ D
  equal : ∀ n, ∀ x ∈ A, χ n =ᶠ[𝓝 x] fun _ => 1
  unit : ∀ n x, χ n x ∈ Icc (0:ℝ) 1
  full : ∀ x ∈ D, ∀ᶠ n in atTop, χ n x = 1

theorem Window.cutoff (w : Window D W A J) : ∃ χ, Cutoff D A χ := by
  let δ (n : ℕ) := (1:ℝ)/(n+1)
  have k : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have p (n : ℕ) : 0 < δ n := by unfold δ; positivity
  let B (n) := A ∪ (closure D ∩ {x | δ n ≤ infDist x Dᶜ})
  have c (n) : IsCompact (B n) := w.compact.union (w.reg.bd.isCompact_closure.inter_right
    (isClosed_le continuous_const (continuous_infDist_pt _)))
  have s (n) : B n ⊆ D := by
    rintro x (hx|⟨_,hx⟩)
    · exact w.interior hx
    by_contra j
    exact (p n).not_ge ((show δ n ≤ infDist x Dᶜ from hx).trans
      (infDist_zero_of_mem (show x ∈ Dᶜ from j)).le)
  choose χ u m l _ e using fun n =>
    (c n).exists_contDiff_cutoff_eventuallyEq_one w.reg.op (s n)
  refine ⟨χ,u,e,fun n _ hx => l n _ (Or.inl hx),fun n x => m n (mem_range_self x),?_⟩
  intro x hx
  have j : 0 < infDist x Dᶜ := by simpa [safe,margin] using
    (show x ∈ safe D 0 0 from (safe_end w.reg 0).symm ▸ hx)
  filter_upwards [k.eventually (gt_mem_nhds j)] with n hn
  exact (l n x (Or.inr ⟨subset_closure hx,le_of_lt hn⟩)).self_of_nhds

theorem Window.test (w : Window D W A J) {χ} (e : Cutoff D A χ)
    (n : ℕ) (g : Space → ℝ) {t : ℝ} (ht : t ∈ I) :
    testFlux (fun x => χ n x * g x) J t = testFlux g J t := by
  apply integral_congr_ae
  filter_upwards [w.off t ht] with x hx
  by_cases l : x ∈ A
  · have v : (fun y => χ n y * g y) =ᶠ[𝓝 x] g := by
      filter_upwards [e.equal n x l] with y hy
      rw [hy,one_mul]
    rw [v.fderiv_eq]
  rw [hx l,map_zero,map_zero]

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

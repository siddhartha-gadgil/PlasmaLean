/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPeaksRanges

/-! # Covering all widths with the two rate estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.PlanarResponse.Opening

open Rel.Kernel Spatial


open MeteredRun

variable {τ β c ε P₀ R₀ N Q D L C Λ tol ρ γ η width U h B : ℝ} {κ : ℝ≥0}
    {w : Device τ β} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {par : Parameters} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A + 7000 ≤ F}
    {α : Fin 6 → ℝ}

variable {A : ℝ → ℝ → ℝ}

/-- Simultaneous positive-width, sharp and unaveraged time controls for
one measured solution. -/
def AllReadings (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s rate w.W C Λ tol)
    (width η γ : ℝ) : Prop :=
  Readings r width η γ ∧ Sections.PeakReadings r η ∧
  ∀ u ∈ Ioc (0:ℝ) 1, ∀ z : ℝ, |z| ≤ 1 → ∀ t ∈ Icc (0:ℝ) 10,
    SI.light^2 * slabRate r z u t < η * |linkedSI w ε Λ|

/-- With active angular diffusion, require one set of launch and dilation
bounds before choosing any width, time, or offset. -/
def AllWidths (w : Device τ β) (ε width η γ : ℝ) : Prop :=
  ∀ {c : ℝ} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {par : Parameters} {P₀ R₀ N Q D L : ℝ} {d₀ : 0 ≤ par.A + 10*N}
    {F : ℝ} {hi : Rel.Collision.A + 7000 ≤ F} {α : Fin 6 → ℝ},
    Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α → (∀ i, 0 < α i) →
    ∃ d > (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ tol, |tol| ≤ d → ∀ C,
      ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
        (fun i s => α i / s^3) w.W C Λ tol, AllReadings r width η γ

theorem NarrowStock.all_widths (n : NarrowStock A) (pos : ∀ R K, 0 ≤ A R K)
    (sh : PolarShape κ ρ w.v w.H) (pr : 0 < ρ) (pη : 0 < η)
    (a : Sections.chargeThreshold ρ ε η (instantCost A κ ρ) < w.l)
    (q : PeakProtected w ε width η γ)
    (f : ResolvedRanges w ε width η γ) : AllWidths w ε width η γ := by
  intro c x y par P₀ R₀ N Q D L d₀ F hi α prep active
  obtain ⟨δ,p,slabs⟩ := NarrowStock.rates n pos prep active sh pr
  obtain ⟨d,pd,v⟩ := q prep active
  obtain ⟨d',pd',k⟩ := f prep δ p
  refine ⟨_,lt_min pd (lt_min pd' p),?_⟩
  filter_upwards [v,k,slabs,eventually_gt_atTop (0:ℝ)] with Λ j g b pl tol pt C r
  obtain ⟨h₁,h₂,h₃⟩ := (show |tol| ≤ d ∧ |tol| ≤ d' ∧ |tol| ≤ δ by simpa [le_min_iff] using pt)
  have h := j tol h₁ C r
  refine ⟨h.1,h.2,?_⟩
  intro u hu z hz t ht
  rcases le_total u δ with l|l
  · exact (mul_le_mul_of_nonneg_left (b tol h₃ C r u ⟨hu.1,l⟩ z hz t ht)
      (sq_nonneg _)).trans_lt (Sections.charge_bound sh.1 pr prep.pe pl pη a)
  exact (g tol h₂ C r).2 u ⟨l,hu.2⟩ z hz t ht


end Conduction.PlanarResponse.Opening
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

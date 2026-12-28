/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPeaksFraction
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpPrepared

/-! # Stability of the current peak under small preparation errors -/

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

/-- One preparation tolerance works for all metered releases with the
chosen settings. Strict positivity of the six angular coefficients is
needed only for the peak conclusion. -/
def PeakProtected (w : Device τ β) (ε width η γ : ℝ) : Prop :=
  ∀ {c : ℝ} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {par : Parameters} {P₀ R₀ N Q D L : ℝ} {d₀ : 0 ≤ par.A + 10*N}
    {F : ℝ} {hi : Rel.Collision.A + 7000 ≤ F} {α : Fin 6 → ℝ},
    Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α → (∀ i, 0 < α i) →
    ∃ d > (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ tol, |tol| ≤ d → ∀ C,
      ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
        (fun i s => α i / s^3) w.W C Λ tol, Readings r width η γ ∧ Sections.PeakReadings r η

theorem NarrowStock.protect (n : NarrowStock A) (pos : ∀ R K, 0 ≤ A R K)
    (sh : PolarShape κ ρ w.v w.H) (pr : 0 < ρ) (pη : 0 < η)
    (a : Sections.chargeThreshold ρ ε η (instantCost A κ ρ) < w.l)
    (q : Protected w ε width η γ)
    (law : ∀ᶠ Λ in atTop, Sections.Currents w κ ρ ε Λ) : PeakProtected w ε width η γ := by
  intro c x y par P₀ R₀ N Q D L d₀ F hi α prep active
  obtain ⟨δ,p,slabs⟩ := NarrowStock.rates n pos prep active sh pr
  obtain ⟨d,pd,v⟩ := q prep
  refine ⟨min d δ,lt_min pd p,?_⟩
  filter_upwards [v,law,slabs,eventually_gt_atTop (0:ℝ)] with Λ k l b pl tol pt C r
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp pt
  have sg := (SheetRun.cube_rates prep.power rfl L).2.2
  have j := k tol h₁ C r
  exact ⟨j,(l sg r).1.peaks prep.pe pl sh.1 pr pη (instantCost_pos pos κ ρ) a p
    (A:=γ * |linkedSI w ε Λ|) (fun _ hz => (j.sharp _ hz).2.1) (b tol h₂ C r)⟩

end Conduction.PlanarResponse.Opening
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

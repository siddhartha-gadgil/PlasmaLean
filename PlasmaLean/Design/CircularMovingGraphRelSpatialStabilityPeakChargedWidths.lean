/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakChargedRates

/-! # All widths and pointwise narrowing when the charged species scatter -/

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


/-- Width thresholds uniform in time and offset. The neutron may have
any nonnegative scattering coefficient, including zero. -/
def ChargedWidths (w : Device τ β) (ε width η γ : ℝ) : Prop :=
  ∀ {c : ℝ} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {par : Parameters} {P₀ R₀ N Q D L : ℝ} {d₀ : 0 ≤ par.A + 10*N}
    {F : ℝ} {hi : Rel.Collision.A + 7000 ≤ F} {α : Fin 6 → ℝ},
    Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α → (∀ i, i ≠ 5 → 0 < α i) →
    ∃ d > (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ tol, |tol| ≤ d → ∀ C,
      ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
        (fun i s => α i / s^3) w.W C Λ tol,
        AllReadings r width η γ ∧ Sections.PointReadings r η γ ∧ Sections.OffsetReadings r η


theorem charged_widths (sh : PolarShape κ ρ w.v w.H) (pr : 0 < ρ) (pη : 0 < η)
    (a : Sections.chargeThreshold ρ ε η (instantCost peakInventory κ ρ) < w.l)
    (law : ∀ᶠ Λ in atTop, Sections.Currents w κ ρ ε Λ)
    (f : ResolvedRanges w ε width η γ) : ChargedWidths w ε width η γ := by
  intro c x y par P₀ R₀ N Q D L d₀ F hi α prep active
  obtain ⟨δ,p,slabs⟩ := prep.charged_rates active sh pr
  obtain ⟨d,pd,k⟩ := f prep δ p
  have pos : ∀ R K, 0 ≤ peakInventory R K := fun _ _ => Conduction.Transit.Heat.thinCost_nonneg _ _
  refine ⟨_,lt_min pd p,?_⟩
  filter_upwards [law,k,slabs,eventually_gt_atTop (0:ℝ),
    Sections.charged_sections w.cap prep.pe d₀ prep.ql prep.power active]
    with Λ raw g b pl exactRead tol pt C r
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp pt
  obtain ⟨j,wide⟩ := g tol h₁ C r
  have sg := (SheetRun.cube_rates prep.power rfl L).2.2
  have time := (raw sg r).1
  have peak := time.peaks prep.pe pl sh.1 pr pη (instantCost_pos pos κ ρ) a p
    (A:=γ * |linkedSI w ε Λ|) (fun _ hz => (j.sharp _ hz).2.1) (b tol h₂ C r)
  have all : AllReadings r width η γ := by
    refine ⟨j,peak,?_⟩
    intro u hu z hz t ht
    rcases le_total u δ with l|l
    · exact (mul_le_mul_of_nonneg_left (b tol h₂ C r u ⟨hu.1,l⟩ z hz t ht)
        (sq_nonneg _)).trans_lt (Sections.charge_bound sh.1 pr prep.pe pl pη a)
    exact wide u ⟨l,hu.2⟩ z hz t ht
  exact ⟨all,(exactRead r).points prep.pe pl all,time.typical prep.pe pl peak⟩

theorem ChargedWidths.all (q : ChargedWidths w ε width η γ) : AllWidths w ε width η γ := by
  intro c x y par P₀ R₀ N Q D L d₀ F hi α prep active
  obtain ⟨d,p,h⟩ := q prep (fun i _ => active i)
  exact ⟨d,p,h.mono (fun _ a _ h C r => (a _ h C r).1)⟩

end Conduction.PlanarResponse.Opening
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

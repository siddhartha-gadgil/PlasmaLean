/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakExistence

/-! # The sharp reading criterion for every sufficiently strong admissible shape -/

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

open Conduction Conduction.PlanarResponse.Opening


namespace Stability.Peak

variable {τ b ε η γ width ρ U₀ : ℝ} {κ : ℝ≥0} {d : Device τ b}


/-- No choice of a particular device is needed to price the spatial
surveys and the angularly resolved readings. Only the common shape
constants enter this threshold. -/
theorem large_readings (pt : 0 < τ) (κ : ℝ≥0) (pr : 0 < ρ)
    (he : 0 < ε) (pη : 0 < η) (pg : 0 < γ) (pw : 0 < width) :
    ∃ M : ℝ, ∀ {b : ℝ} (d : Device τ b), PolarShape κ ρ d.v d.H → M < d.l →
      AllWidths d ε width η γ := by
  obtain ⟨h,ph,band⟩ := Conduction.uniform_band pr
  obtain ⟨B,_,g⟩ := global_slabs κ ρ pr
  refine ⟨max (max (threshold τ ε η h ρ κ) (threshold τ ε η ρ ρ κ))
    (max (max (meridianThreshold κ ρ ε η width) (meridianThreshold κ ρ ε (η/18) SI.light))
      (max (Sections.chargeThreshold ρ ε γ B)
        (max (Sections.chargeThreshold ρ ε η (2 * instantCost snapshotCost κ ρ))
          (Sections.chargeThreshold ρ ε η (instantCost peakInventory κ ρ))))),?_⟩
  intro b d sh large
  simp only [max_lt_iff] at large
  obtain ⟨⟨t,s⟩,⟨u,k⟩,e,w,m⟩ := large
  let U := 4*twoFaceCost κ/countFloor ρ
  have pop : ∀ᶠ Λ : ℝ in atTop, PopulationAt d.v U Λ :=
    (eventually_ge_atTop 26).mono fun _ hl => sh.1.population d pr hl
  have design := sh.1.tuned d pt pr ph he pη t (band d.wall sh.1)
  have s₀ := PolarShape.sharp_sections d pr sh he pη k
  have f := PolarShape.centered d pr sh (lt_min ph pr) (min_le_right _ _) he pη pw u
  have law := Sections.currents d sh pr he pη k
  have measured : ∀ᶠ Λ in atTop, d.MeasuredAt h ρ U ε η width Λ := by
    filter_upwards [eventually_gt_atTop 0,design,pop,sh.1.responses d pt pr he pη s,f,s₀]
      with Λ pl des pop r a tr
    exact ⟨des,pop,r,a.fixed (lt_min ph pr) pl,a,tr⟩
  have q : Conduction.PlanarResponse.Opening.Protected d ε width η γ :=
    g.protected sh pr pg e measured law
  have z : ResolvedRanges d ε width η γ := Conduction.PlanarResponse.Opening.Protected.resolved q sh pr pη w
  have pos : ∀ R K, 0 ≤ peakInventory R K := fun _ _ => Conduction.Transit.Heat.thinCost_nonneg _ _
  have x : PeakProtected d ε width η γ := NarrowStock.protect narrow_stock pos sh pr pη m q law
  intro c x' y' par P₀ R₀ N Q D L d₀ F hi α prep active
  exact NarrowStock.all_widths narrow_stock pos sh pr pη m x z prep active

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakMeasuredRates

/-! # A common geometric threshold for sharp readings without activation -/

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


theorem large_protected (pt : 0 < τ) (κ : ℝ≥0) (pr : 0 < ρ)
    (he : 0 < ε) (pη : 0 < η) (pg : 0 < γ) (pw : 0 < width) :
    ∃ M : ℝ, ∀ {b : ℝ} (d : Device τ b), PolarShape κ ρ d.v d.H → M < d.l →
      Conduction.PlanarResponse.Opening.Protected d ε width η γ ∧
      ∀ᶠ Λ in atTop, Sections.Currents d κ ρ ε Λ := by
  obtain ⟨h,ph,band⟩ := Conduction.uniform_band pr
  obtain ⟨B,_,g⟩ := global_slabs κ ρ pr
  refine ⟨max (max (threshold τ ε η h ρ κ) (threshold τ ε η ρ ρ κ))
    (max (max (meridianThreshold κ ρ ε η width) (meridianThreshold κ ρ ε (η/18) SI.light))
      (Sections.chargeThreshold ρ ε γ B)),?_⟩
  intro b d sh large
  simp only [max_lt_iff] at large
  obtain ⟨⟨t,s⟩,⟨u,k⟩,e⟩ := large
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
  exact ⟨q,law⟩

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

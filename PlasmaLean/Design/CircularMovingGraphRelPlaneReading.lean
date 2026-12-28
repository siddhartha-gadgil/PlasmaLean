/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPlaneAverage

/-! # A sharp trace uniform over all settings and reading times -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation

open Sample

variable {W : Set Space}
    {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {κ : ℝ≥0} {ρ φ w t : ℝ}

variable {τ b : ℝ} {d : Device τ b} {x₀ : Rel.Kernel.Zone d.a c 1}
    {y₀ : Rel.Kernel.Zone d.a c 0.9}
variable (r : MeteredRun d.v d.H x₀ y₀ ε P P₀ R N Q L s rate W C Λ tol)


/-- A prescribed plane carries a canonical signed charge transfer, in
coulombs. It is the zero-width limit of actual SI transfers. -/
structure SharpReading (z limit : ℝ) : Prop where
  initial : sharpFlux r 0 z = 0
  flux : ∀ t ∈ Icc (0:ℝ) 10,
    Tendsto (Offset.mean (coulombs r t) z) (𝓝[>] 0) (𝓝 (sharpFlux r t z))
  transfer : ∀ t ∈ Icc (0:ℝ) 10, ∀ u ∈ Icc (0:ℝ) 10, t ≤ u →
    Tendsto (Offset.mean (fun s => ∫ a in t..u, amperes r a s) z) (𝓝[>] 0)
      (𝓝 (sharpTransfer r t u z)) ∧
    sharpTransfer r t u z = sharpFlux r t z - sharpFlux r u z ∧
    |sharpTransfer r t u z| < limit

/-- The tolerance is measured in seconds of linked winding current.
The order of quantifiers excludes tuning to a pulse or a plane. -/
def SharpSections (d : Device τ b) (ε δ Λ : ℝ) : Prop :=
  ∀ {c : ℝ} {x : Rel.Kernel.Zone d.a c 1} {y : Rel.Kernel.Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ},
    Singular L rate →
    ∀ r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol,
      (∀ t ∈ Icc (0:ℝ) 10, RegularFlux r SI.light t) ∧
        ∀ z ∈ Ioo (-SI.light) SI.light, SharpReading r z (δ * |linkedSI d ε Λ|)

variable {δ : ℝ}

theorem PolarShape.sharp_sections (d : Device τ b) (pr : 0 < ρ)
    (sh : PolarShape κ ρ d.v d.H) (he : 0 < ε) (pδ : 0 < δ)
    (large : meridianThreshold κ ρ ε (δ/18) SI.light < d.l) :
    ∀ᶠ Λ : ℝ in atTop, SharpSections d ε δ Λ := by
  have l := light_pos
  have p : 0 < δ/18 := by positivity
  have z := PolarShape.centered d pr sh pr le_rfl he p l large
  filter_upwards [z,sh.1.meridian d.wall pr le_rfl,sh.1.separated_band pr (2*SI.light),
    eventually_ge_atTop (1/SI.light)] with Λ g ready sep sz
  have h : 1 ≤ SI.light*Λ := by rw [mul_comm]; exact (div_le_iff₀ l).mp sz
  have get := g SI.light ⟨le_rfl,by linarith⟩
  have sub := get.1
  rw [strip_origin] at sub
  have big := (g (2*SI.light) ⟨by linarith,by linarith⟩).1
  rw [strip_origin] at big
  intro c x y P P₀ R N Q L C tol s rate sg r
  have a := fun t (ht : t ∈ Icc (0:ℝ) 10) =>
    regular_flux r d.wall he sg ready l sep big ht
  have b := fun t (ht : t ∈ Icc (0:ℝ) 10) =>
    offset_variation r sh pr he sg ready.1 h p large ht
  refine ⟨a,?_⟩
  intro z m
  refine ⟨sharp_initial r z,fun t ht => (a t ht).limit m,?_⟩
  intro t ht u hu le
  have k := sharp_limit r d.wall he ready sub ht hu le (a t ht) (a u hu) m
  have e := sharp_balance r d.wall he ready sub ht hu le (a t ht) (a u hu) m
  refine ⟨e.symm ▸ k,e,?_⟩
  rw [e]
  exact (sharp_uniform r a ((get.2 sg r).1) b m ht hu).trans_eq (by ring)

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

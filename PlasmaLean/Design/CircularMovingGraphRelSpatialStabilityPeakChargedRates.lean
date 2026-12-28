/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakThin

/-! # Sharper aperture control using only charged-species smoothing -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval NNReal
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening
open Conduction.Transit Conduction.Bands GraphMetric.Cuts MeteredRun

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}


variable {α : Fin 6 → ℝ} {A : ℝ → ℝ → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
    {κ : ℝ≥0} {ρ : ℝ}

theorem Prepared.charged_rates
    (prep : Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α) (active : ∀ i, i ≠ 5 → 0 < α i)
    (shape : PolarShape κ ρ w.v w.H) (pr : 0 < ρ) :
    ∃ η > (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ tol, |tol| ≤ η → ∀ C,
      ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
        (Sensors.radial _ d₀ F hi) (fun i s => α i/s^3) w.W C Λ tol,
      ∀ u ∈ Ioc (0:ℝ) η, ∀ z : ℝ, |z| ≤ 1 → ∀ t ∈ Icc (0:ℝ) 10,
        slabRate r z u t ≤ instantCost peakInventory κ ρ * Λ := by
  refine uniform_strips (E:=fun Λ tol C => MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
        (Sensors.radial _ d₀ F hi) (fun i s => α i/s^3) w.W C Λ tol)
    (fun {Λ _ _} r u z => ∀ t ∈ Icc (0:ℝ) 10,
      slabRate r z u t ≤ instantCost peakInventory κ ρ * Λ) ?_
  intro scale amp budget r large p vanish u z pu hu off
  have ex := prep.growing (r:=r) large p vanish
  have stock : LocalSnapshots r u peakInventory := by
    intro j side q K a R pr
    obtain ⟨δ,pδ,bd⟩ := ex.charged_snapshots prep.bd prep.large side q a R pr active
    filter_upwards [bd,hu.eventually_le_const pδ] with n hn h z hz t ht
    exact hn z hz t ht _ ⟨pu n,h⟩
  have s := LocalSnapshots.uniform stock ex prep.pe
    (fun _ _ => Heat.thinCost_nonneg _ _) shape pr pu (hu.eventually_le_const zero_lt_one)
  filter_upwards [s] with n hn using hn _ (off n)

end Opening
end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

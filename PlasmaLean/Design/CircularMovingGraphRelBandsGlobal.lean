/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBandsUniform
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpInterface

/-! # Absolute slab estimates with a common preparation tolerance -/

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


variable {amp scale budget : ℕ → ℝ} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}

variable {κ : ℝ≥0} {ρ : ℝ}

theorem Prepared.uniform_slabs (prep : Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α)
    (shape : PolarShape κ ρ w.v w.H) (pr : 0 < ρ) :
    ∃ η > (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ tol, |tol| ≤ η → ∀ C,
      ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
        (Sensors.radial _ d₀ F hi) (fun i s => α i/s^3) w.W C Λ tol,
      ∀ u ∈ Ioc (0:ℝ) η, ∀ z : ℝ, |z| ≤ 1 →
        (2*u)⁻¹ * (∫ t in Ioc 0 10, ∫ x in {x : Space | |x 1-z| ≤ u},
          observation r t x) ≤ coverCost κ ρ * Λ := by
  refine uniform_strips (E:=fun Λ tol C => MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
        (Sensors.radial _ d₀ F hi) (fun i s => α i/s^3) w.W C Λ tol)
    (fun {Λ _ _} r u z => (2*u)⁻¹ *
      (∫ t in Ioc 0 10, ∫ x in {x : Space | |x 1-z| ≤ u},
        observation r t x) ≤ coverCost κ ρ * Λ) ?_
  intro scale amp budget r large p vanish u z pu hu off
  exact (prep.growing (r:=r) large p vanish).global_passage
    prep.pe shape pr prep.bd prep.large pu hu off

theorem global_slabs (κ : ℝ≥0) (ρ : ℝ) (pr : 0 < ρ) :
    ∃ B > (0:ℝ), GlobalSlabs κ ρ B := by
  refine ⟨coverCost κ ρ,coverCost_pos _ _,?_⟩
  intro τ β w shape c x y ε par P₀ R₀ N Q D L d₀ F hi α prep
  obtain ⟨η,p,a⟩ := prep.uniform_slabs shape pr
  refine ⟨η,p,?_⟩
  filter_upwards [a] with Λ q tol b C r
  filter_upwards [Ioc_mem_nhdsGT p] with u h using q tol b C r u h

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

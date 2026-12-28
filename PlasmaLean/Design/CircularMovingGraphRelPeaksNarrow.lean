/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPeaksFixed

/-! # Dilation and launch error uniform over all small resolutions -/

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


/-- The transverse inventory statement needed at vanishing width. The
order of quantifiers permits every momentum and detector regularization
constant to depend on the particular preparation, while the final local
coefficient only depends on radius and transversality. -/
def NarrowStock (A : ℝ → ℝ → ℝ) : Prop :=
  ∀ {τ β : ℝ} (w : Device τ β)
    {c : ℝ} {x : Zone w.a c 1} {y : Zone w.a c 0.9} {ε : ℝ}
    {par : Parameters} {P₀ R₀ N Q D L : ℝ} {d₀ : 0 ≤ par.A + 10*N}
    {F : ℝ} {hi : Rel.Collision.A + 7000 ≤ F} {α : Fin 6 → ℝ},
    Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α → (∀ i, 0 < α i) →
    ∀ {scale amp budget : ℕ → ℝ}
      (r : ∀ n, MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
        (Sensors.radial _ d₀ F hi) (fun i s => α i/s^3) w.W (budget n) (scale n) (amp n)),
      Growing r α par.A P₀ → ∀ u : ℕ → ℝ, (∀ n, 0 < u n) → Tendsto u atTop (𝓝 0) →
        LocalSnapshots r u A

variable {α : Fin 6 → ℝ} {A : ℝ → ℝ → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
    {κ : ℝ≥0} {ρ : ℝ}

theorem NarrowStock.rates (narrow : NarrowStock A)
    (pos : ∀ R K, 0 ≤ A R K)
    (prep : Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α) (active : ∀ i, 0 < α i)
    (shape : PolarShape κ ρ w.v w.H) (pr : 0 < ρ) :
    ∃ η > (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ tol, |tol| ≤ η → ∀ C,
      ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
        (Sensors.radial _ d₀ F hi) (fun i s => α i/s^3) w.W C Λ tol,
      ∀ u ∈ Ioc (0:ℝ) η, ∀ z : ℝ, |z| ≤ 1 → ∀ t ∈ Icc (0:ℝ) 10,
        slabRate r z u t ≤ instantCost A κ ρ * Λ := by
  refine uniform_strips (E:=fun Λ tol C => MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
        (Sensors.radial _ d₀ F hi) (fun i s => α i/s^3) w.W C Λ tol)
    (fun {Λ _ _} r u z => ∀ t ∈ Icc (0:ℝ) 10,
      slabRate r z u t ≤ instantCost A κ ρ * Λ) ?_
  intro scale amp budget r large p vanish u z pu hu off
  have ex := prep.growing (r:=r) large p vanish
  have s := LocalSnapshots.uniform (narrow w prep active r ex u pu hu) ex prep.pe
    pos shape pr pu (hu.eventually_le_const zero_lt_one)
  filter_upwards [s] with n hn using hn _ (off n)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalTransfer
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalSelectedInterval

/-! # Extraction after selecting species -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Physical
variable (r : Physical d L hi α K) (A₀ : Set (Fin 6))

theorem selected_typical (g : Fast.RadialTrial χ) (p : 0 < τ₀)
    (bound : ∀ᶠ n in atTop, ∀ t ∈ Icc τ₀ (10 : ℝ),
      Bound ((Mild.marked A₀).indicator (Angular.discrepancy (r.evolution.run n).f χ t)) η) :
    ∀ᵐ t ∂volume.restrict (Ioo τ₀ (10 : ℝ)), ∃ f,
      r.Frame t f ∧ Bound ((Mild.marked A₀).indicator (f - eval χ t)) η := by
  have a : Ioo τ₀ (10 : ℝ) ⊆ Ioc 0 10 :=
    fun _ ht => ⟨p.trans ht.1, ht.2.le⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset a r.weak_frames,
    ae_restrict_mem measurableSet_Ioo] with t u ht
  obtain ⟨f, m, q⟩ := u
  refine ⟨f, m, Fast.selected_bound A₀ g.test tendsto_const_nhds (r.frame_mem m) q ?_⟩
  exact (r.evolution.sample.mono.tendsto_atTop.eventually bound).mono
    fun _ h => h t (Ioo_subset_Icc_self ht)

/-- Restrict to any collection of species. No bounds on the
discrepancy of the other components enter the argument. -/
theorem transfer_charged (g : Fast.RadialTrial χ) (p : 0 < τ₀) (l : τ₀ < 10)
    (n : ∀ i, 0 ≤ α i)
    (bound : ∀ᶠ n in atTop, ∀ t ∈ Icc τ₀ (10 : ℝ),
      Bound ((Mild.marked A₀).indicator (Angular.discrepancy (r.evolution.run n).f χ t)) η) :
    ∀ t ∈ Icc τ₀ (10 : ℝ), ∃ f : Species.Phase → ℝ,
      Bound ((Mild.marked A₀).indicator (f - eval χ t)) η ∧
      ∀ᵐ x, ∀ᵐ y ∂Species.μ, f (x, y) = r.cells t x y := by
  intro t ht
  have ih := memLp_one_iff_integrable.mp (Every.env_lp b.P b.box (Λ * b.R + 10) L 1)
  obtain ⟨f,j,k⟩ := Fast.selected_interval A₀ g.test p l ih
    (Every.env_lp _ b.box _ _ 2) (r.time_test n) (r.selected_typical A₀ g p bound) ht
  refine ⟨f,k,?_⟩
  filter_upwards [r.identify (show t ∈ Icc (0 : ℝ) 10 from ⟨p.le.trans ht.1, ht.2⟩) j]
    with x y
  exact y.symm

end Physical

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

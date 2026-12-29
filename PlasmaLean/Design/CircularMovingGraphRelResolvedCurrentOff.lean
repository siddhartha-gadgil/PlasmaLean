/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStatic
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRegions

/-! # Vanishing current outside the two modified layers -/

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
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c e M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x e M 10} {a : Space} {z : ℝ → Space → Cell}

open PlanarCap CompleteRun Rel.Kernel.Local.Reaction

namespace BalancedPulse
variable (d : BalancedPulse b W S w Λ L F hi rate)

variable (cover : Covers b y) (g : d.evolution.Traced z) (sg : Sample.Singular L rate)
include cover g sg

theorem local_current {t : ℝ} (ht : t ∈ Icc 0 10) :
    ∀ᵐ a ∂volume, a ∉ cthickening 13 (modified v W w Λ) →
      Discrepancy.Exterior.cellFlow masses (charges e) (z t a) = 0 := by
  filter_upwards [d.local_piece cover g sg t ht] with a f h
  specialize f h
  by_cases i : a ∈ scaledInner v.v Λ
  · rw [f.first i]
    exact radial_zero masses_pos _ (inventory x).radial ((inventory x).cell_ae t)
  by_cases o : a ∈ scaledOuter v.v Λ
  · rw [f.second o i]
    exact radial_zero masses_pos _ (inventory y).radial ((inventory y).cell_ae t)
  rw [f.outside o,cellFlow]
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with p hp
  rw [hp,Pi.zero_apply,zero_smul]
  rfl

theorem current_support :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), ∀ᵐ a ∂volume,
      a ∉ cthickening 13 (modified v W w Λ) → (-d.evolution.J t) a = 0 := by
  filter_upwards [g.slices,d.evolution.whole.current,ae_restrict_mem measurableSet_Ioc]
    with t a b ht
  filter_upwards [a,b,d.local_current cover g sg (Ioc_subset_Icc_self ht),
    Lp.coeFn_neg (d.evolution.J t)] with y hx hy hz hn h
  rw [hn,Pi.neg_apply,hy,neg_eq_zero]
  rw [hx] at hz
  exact hz h

end BalancedPulse

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

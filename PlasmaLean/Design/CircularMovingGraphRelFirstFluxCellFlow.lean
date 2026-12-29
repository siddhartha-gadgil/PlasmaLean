/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxCellWeights

/-! # Exact sum of kinetic currents and measured transfers over velocity cells -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

open Cuts.PhaseMoment

variable {ε : ℝ} {w : Space → ℝ} {u : Capped W}

def cellFlux (u : Capped W) (w : Space → ℝ) := PhaseMoment.mean u.R (Cuts.transport u.f u.V w)
def cellSource (u : Capped W) (w : Space → ℝ) := PhaseMoment.mean u.R (Cuts.forcing u.f u.S u.A u.Ω w)
def release (D : Set Space) (u : Capped W) (w : Space → ℝ) :=
  exported D (u.moment w) (cellSource u w)

namespace Covering

variable (P : Covering u.V u.R ε)

theorem flow_sum (c : ContDiff ℝ ∞ w) (t : ℝ) (x : Space) :
    cellFlux u w t x = ∑ v ∈ P.j, cellFlux u (P.weight w v) t x := by
  unfold cellFlux PhaseMoment.mean
  rw [← integral_finsetSum P.j (f:=fun v => Cuts.transport u.f u.V (P.weight w v) t x)
    (fun v _ => (u.flows (P.test c v)).slice t x)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
  simp only [Cuts.transport,← Finset.sum_smul,← Finset.sum_mul,P.total w (ball_subset_closedBall hp)]

theorem release_sum (a : Probes D) (sub : D ⊆ W) (c : ContDiff ℝ ∞ w)
    {t : ℝ} (h : t ∈ Icc 0 10) :
    release D u w t = ∑ v ∈ P.j, release D u (P.weight w v) t := by
  obtain ⟨M,m⟩ := u.balance c
  choose d q using fun v => u.balance (P.test c v)
  exact a.additive m q sub h P.j (P.flow_sum c)

end Covering

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

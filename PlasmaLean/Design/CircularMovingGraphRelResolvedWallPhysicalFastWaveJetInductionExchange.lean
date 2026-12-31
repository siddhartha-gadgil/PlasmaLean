/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetForecastLaw

/-! # Released dipoles during a finite or saturated exposure -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Exposure
open Onset.Relaxation
namespace Moment
open Spectral.Full (decay decay_cont)

variable {a₀ : Preparation} {Z₀ : Zone a₀ c 1} {q R G₀ : ℝ}
    {Ω : Set Space} {Y₀ : Data} (l : SpatialLaunch Z₀ q R G₀ K Ω Y₀)
    {X : Species.Phase → ℝ}

open Spectral.Full (stage decode stage_decode realTime)

theorem relaxed_cont (i : Fin 6) : Continuous (relaxed l i) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases j : u = ⊤
  · subst u
    rw [ContinuousAt,Metric.tendsto_nhds]
    intro ε h
    obtain ⟨R,w⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp (saturation l i)) ε h)
    filter_upwards [lt_mem_nhds (ENNReal.ofReal_lt_top (r:=max R 0))] with x k
    rw [relaxed,relaxed,ite_eq_left rfl]
    split
    · simpa using h
    rename_i p
    exact w _ ((le_max_left ..).trans ((ENNReal.ofReal_lt_iff_lt_toReal (le_max_right R 0) p).mp k).le)
  rw [ContinuousAt,show relaxed l i u = _ from ite_eq_right j]
  have q : Tendsto ENNReal.toReal (𝓝 u) (𝓝[Ici 0] u.toReal) :=
    tendsto_nhdsWithin_iff.mpr ⟨ENNReal.tendsto_toReal j,
      Eventually.of_forall fun _ => ENNReal.toReal_nonneg⟩
  apply ((Relaxation.continuous l i _ ENNReal.toReal_nonneg).tendsto.comp q).congr'
  filter_upwards [gt_mem_nhds (lt_top_iff_ne_top.mpr j)] with x i
  exact (ite_eq_right (show x < ⊤ from i).ne).symm

/-- Instantaneous missing current, with infinite exposure interpreted as
complete loss of the corresponding dipole at every positive time. -/
def released (A : Fin 6 → ℝ≥0∞) :=
  relaxed l 0 (A 0) + relaxed l 2 (A 2)

theorem released_cont : Continuous (released l) :=
  ((relaxed_cont l 0).comp (continuous_apply 0)).add
    ((relaxed_cont l 2).comp (continuous_apply 2))

def exchange (A : Fin 6 → ℝ≥0∞) (s : ℝ) :=
  released l (stage (decode A) s)

theorem exchange_cont (A : Fin 6 → ℝ≥0∞) : Continuous (exchange l A) :=
  (released_cont l).comp (Spectral.Full.stage_cont _)

/-- Integral of the missing current over the elapsed fraction of the
measurement interval, so its endpoint is the electric field coefficient. -/
def accumulated (A : Fin 6 → ℝ≥0∞) (s : ℝ) :=
  ∫ u in (0:ℝ)..s, exchange l A u

theorem accumulated_deriv (A : Fin 6 → ℝ≥0∞) (s : ℝ) :
    HasDerivAt (accumulated l A) (exchange l A s) s :=
  intervalIntegral.integral_hasDerivAt_right ((exchange_cont l A).intervalIntegrable _ _)
    (exchange_cont l A).stronglyMeasurable.stronglyMeasurableAtFilter
    (exchange_cont l A).continuousAt

theorem accumulated_cont (A : Fin 6 → ℝ≥0∞) : Continuous (accumulated l A) :=
  continuous_iff_continuousAt.mpr fun s => (accumulated_deriv l A s).continuousAt

end Moment

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

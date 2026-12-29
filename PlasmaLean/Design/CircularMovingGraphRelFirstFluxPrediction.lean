/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxBallistic

/-! # The six kinetic inputs to the first geometric crossing calculation -/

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

open CoilControl.SmoothBoundary CurvedFace CoilControl.Newton Sheet
open MaxwellGroup.Kirchhoff Fields.QSRank
open scoped Interval

variable {D : Set Space} {t : ℝ}

namespace Surface

variable (b : Surface D) (a : Probes D) {p : Preparation} {c N : ℝ} (z : Zone p c N)

def prediction (i : Fin 6) (w : Space → ℝ) (t : ℝ) :=
  ∫ x, w x * ballistic D (a.g t) t (Profile.speedVector (masses i) x) ∂initialLaw z i

theorem prediction_limit (i : Fin 6) {w : Space → ℝ} (r : Radial w) (j : Measurable w)
    (h : Integrable w (initialLaw z i)) :
    Tendsto (prediction a z i w) (𝓝[>] 0) (𝓝 (b.area * (moment z i w/4))) := by
  let : IsFiniteMeasure (initialLaw z i) := (launch z i).finite
  apply b.ballistic_limit a (launch z i).spherical r j
  exact h.mul_bdd (spherical_current (launch z i).spherical (masses_pos i)).1.norm.aestronglyMeasurable
    (c:=1) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (show 0 ≤ speed (masses i) x from norm_nonneg _)]
      exact (shell_bounds (masses_pos i) x).2)

theorem number_limit (i : Fin 6) :
    Tendsto (prediction a z i (fun _ => 1)) (𝓝[>] 0)
      (𝓝 (b.area * (moment z i (fun _ => 1)/4))) := by
  let : IsFiniteMeasure (initialLaw z i) := (launch z i).finite
  exact b.prediction_limit a z i (fun _ _ => rfl) measurable_const (integrable_const _)

theorem power_limit (i : Fin 6) :
    Tendsto (prediction a z i (shellK (masses i))) (𝓝[>] 0)
      (𝓝 (b.area * (moment z i (shellK (masses i))/4))) := by
  let : IsFiniteMeasure (initialLaw z i) := (launch z i).finite
  have m := (shellK_smooth (masses_pos i)).continuous.measurable
  apply b.prediction_limit a z i _ m
  · apply Integrable.of_bound m.aestronglyMeasurable 200
    exact (launch z i).cut.mono fun x u => (Real.norm_of_nonneg (shellK_nonneg _ x)).trans_le u
  intro e x
  simp only [shellK,e.norm_map]

end Surface

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

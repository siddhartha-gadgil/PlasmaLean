/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragSurvey

/-! # Strict drag contrast for a physical pulse and spatially varying detectors -/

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

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

namespace Drag

variable {τ b c Λ k t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {D : Set Space}
    {E F : Space → Draw → ℝ → ℝ}

variable {i o : Regime (t/k)}

/-- The detector integration includes both regions, even when their
critical energies and slowing times differ. -/
theorem field_gap (p : 0 < k) (m : 0 < volume.real D)
    (hi : Survey d Λ k t D i o E c) (lo : Survey d Λ k t D i o F c) :
    Gap (∫ w in D, field d x y Λ k t 350 F w) (∫ w in D, field d x y Λ k t 1500 E w) := by
  classical
  apply aggregate (μ:=volume.restrict D) _ (lo.integrable m) (hi.integrable m)
  · filter_upwards [hi.inner,lo.inner,hi.outer,lo.outer] with w h j a b
    unfold field
    by_cases u : w ∈ central d Λ k
    · rw [ite_eq_left u,ite_eq_left u]
      exact signal_gap x p i.pos i.range i.interval (h u) (j u)
    rw [ite_eq_right u,ite_eq_right u]
    exact signal_gap y p o.pos o.range o.interval (a u) (b u)
  rw [Measure.restrict_apply_univ]
  exact (ENNReal.toReal_pos_iff.mp m).1

open scoped Classical in
def marginal (d : Device τ b) (x : Zone d.a c 1) (y : Zone d.a c 0.9)
    (Λ k t u : ℝ) (w : Space) :=
  if w ∈ central d Λ k then source x k t u else source y k t u

variable {a ρ H h δ e Bmax η minD Z G : ℝ} {α : Fin 6 → ℝ} {draw : ℝ≥0}
    {w : Sample d x y a α draw}

/-- In each age slice the actual instantaneous neutron birth intensity
is recovered. The null set may depend on the slice. -/
theorem source_marginal (s : Whole w ρ H h δ e Bmax η minD Z G)
    (m : MeasurableSet D) (sub : D ⊆ shielded d w.Λ (a^2))
    {u : ℝ} (hu : t-u ∈ Icc 0 (a^2*10)) :
    ∀ᵐ v ∂volume.restrict D, marginal d x y w.Λ (a^2) t u v =
      production (a^2) d.a.p w.P (ReactionLaw.distribution (a^2) w.run.cells (t-u) v) := by
  classical
  have p := pow_pos s.exterior.protected_pulse.scale 2
  filter_upwards [local_cells w.run p hu m sub] with v r
  unfold marginal
  by_cases j : v ∈ central d w.Λ (a^2)
  · rw [ite_eq_left j,r.1 j]
    exact source_eq x (inventory x) p w.hc w.hq hu
  rw [ite_eq_right j,r.2 j]
  exact source_eq y (inventory y) p w.hc w.hq hu

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

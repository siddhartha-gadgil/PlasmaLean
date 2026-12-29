/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticReadings

/-! # Both homogeneous zones and any positive finite sample of either -/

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

variable {k t c N : ℝ} {a : Preparation} {P : Parameters} {z : Zone a c N}

theorem reference (p : 0 < k) (hc : P.c = c) (hq : P.q = 0.01)
    (h : t ∈ Icc 0 (k*10)) (v : Inventory z) :
    let f := ReactionLaw.population k (v.cell (t/k))
    Band k t (helium f) (production k a.p P f) := by
  have ht := clock_time p h
  have nr : 0 < (Kernel.rates z.fit a.ht z.d).rate (t/k) := rate_pos z.d ht
  have dn : 0 < N := (by norm_num : (0:ℝ) < 0.9).trans_le z.density.1
  dsimp only
  rw [production,gate_eq _ _ p,ReactionLaw.pair,mul_left_comm (rawGate _ _) (k⁻¹^2),
    ← Operation.events,Operation.reference_events v hc hq ht,
    helium,count_eq,Operation.reference_fast v ht]
  refine ⟨by positivity,?_⟩
  have e (F r : ℝ) (pos : 0 < r) :
      10^20 * (k⁻¹ * (N * F)) / (10^20 * (k⁻¹^2 * (N * r))) = k * (F / r) := by
    field_simp
  rw [e _ _ nr]
  have q := Rel.Diagnostic.zone z ht
  exact ⟨mul_le_mul_of_nonneg_left q.1 p.le,mul_le_mul_of_nonneg_left q.2 p.le⟩

/-- Measurements are taken at each prescribed time. An exceptional
null set in space may depend on that time. -/
theorem volume_band {D : Set Space} {f : Space → ReactionLaw.Phase}
    (p : 0 < k) (hc : P.c = c) (hq : P.q = 0.01) (h : t ∈ Icc 0 (k*10))
    (v : Inventory z) (m : 0 < volume.real D)
    (e : ∀ᵐ w ∂volume.restrict D, f w = ReactionLaw.population k (v.cell (t/k))) :
    Band k t (∫ w in D, helium (f w)) (∫ w in D, production k a.p P (f w)) := by
  have eq (g : ReactionLaw.Phase → ℝ) :
      (∫ w in D, g (f w)) = volume.real D * g (ReactionLaw.population k (v.cell (t/k))) := by
    rw [← smul_eq_mul,← setIntegral_const]
    exact integral_congr_ae (e.mono fun _ eq => congrArg g eq)
  rw [eq helium,eq (production k a.p P)]
  exact (reference p hc hq h v).scale m

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

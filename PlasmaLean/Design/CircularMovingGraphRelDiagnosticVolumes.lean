/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticMixture
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionSample

/-! # The inventory diagnostic on every protected observation volume -/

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

variable {τ b c ε tol k t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s α d.W C Λ tol)

/-- The finite-propagation margin around both interfaces dilates with
the clock. Any subset of this region can sample both density levels. -/
def shielded (d : Device τ b) (Λ k : ℝ) : Set Space :=
  region k ((Dilation.back (SI.light*Λ) ⁻¹' core d.v.S d.v.w) \
    MeteredRun.collar d.v (SI.light*Λ) (SI.light*13))

def central (d : Device τ b) (Λ k : ℝ) : Set Space :=
  region k (Dilation.back (SI.light*Λ) ⁻¹' core d.v.R d.v.z)

variable {D : Set Space}

theorem local_cells (p : 0 < k) (ht : t ∈ Icc 0 (k*10))
    (m : MeasurableSet D) (sub : D ⊆ shielded d Λ k) :
    let f := ReactionLaw.distribution k r.cells t
    ∀ᵐ w ∂volume.restrict D,
      (w ∈ central d Λ k → f w = ReactionLaw.population k ((inventory x).cell (t/k))) ∧
      (w ∉ central d Λ k → f w = ReactionLaw.population k ((inventory y).cell (t/k))) := by
  intro f
  have q := Measure.quasiMeasurePreserving_smul (volume : Measure Space)
    (inv_ne_zero p.ne')
  filter_upwards [ae_restrict_mem m,
    ae_restrict_of_ae (q.ae (r.phase_off (clock_time p ht)))] with w h e
  have z := e (sub h).2
  exact ⟨fun i => congrArg (ReactionLaw.population k) (z.first i),
    fun i => congrArg (ReactionLaw.population k) (z.second (sub h).1 i)⟩

/-- A single pulse yields the same diagnostic for almost every position
at each prescribed time, and for the ratio of the spatial integrals. -/
theorem observe (p : 0 < k) (hc : P.c = c) (hq : P.q = 0.01) (ht : t ∈ Icc 0 (k*10))
    (m : MeasurableSet D) (sub : D ⊆ shielded d Λ k) (pos : 0 < volume.real D) :
    let f := ReactionLaw.distribution k r.cells t
    (∀ᵐ w ∂volume.restrict D, Band k t (helium (f w)) (production k d.a.p P (f w))) ∧
    Band k t (∫ w in D, helium (f w)) (∫ w in D, production k d.a.p P (f w)) := by
  intro f
  have eq := local_cells r p ht m sub
  have i := reference p hc hq ht (inventory x)
  have o := reference p hc hq ht (inventory y)
  have ma : MeasurableSet (central d Λ k) :=
    (d.v.dom.oi.measurableSet.preimage (back_meas (SI.light*Λ))).preimage (back_meas k)
  refine ⟨?_,mixture i o pos ma eq⟩
  filter_upwards [eq] with w e
  unfold f
  by_cases b : w ∈ central d Λ k
  · rw [e.1 b]
    exact i
  rw [e.2 b]
  exact o

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

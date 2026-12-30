/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableSurvival

/-! # Global domination by the measured phase and reaction envelopes -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Tree.Kinetic

open Rel.Kernel.Local.Reaction Rel.Transfer
open MeteredRun Conduction Planar.Kinetic
namespace Orbit.Magnetic
open Occupation.Variable
variable {B : Space → Space} {k : Collar B} {R : Measure Book}
    {K C P V σ ρ η ζ ξ Θ H : ℝ} {i : Fin 4} {D U : Set Space} {r : Measurement d}

open Gross.Tree.Kinetic.Joint

def ceilingLaw (N P : ℝ) : Measure Space :=
  ENNReal.ofReal (10^20 * N) • volume.restrict (closedBall 0 P)

theorem ceiling_measure {u : Species.Momentum → ℝ} {f : Space → ℝ}
    {m : Fin 6} {N P R : ℝ} (h : Spatial.Matches R m (fun v => 10^20 * u v) f)
    (a : ∀ᵐ p ∂Species.μ, u p ≤ N) (j : ∀ᵐ p ∂Species.μ,
      p.2 ∉ closedBall (0:Space) P → u p = 0) :
    (PhaseMoment.cap R).withDensity (fun p => ENNReal.ofReal (f p)) ≤ ceilingLaw N P := by
  rw [PhaseMoment.cap,← withDensity_indicator measurableSet_ball,ceilingLaw,
    ← withDensity_const,← withDensity_indicator measurableSet_closedBall]
  apply withDensity_mono
  filter_upwards [h,species_ae a m,species_ae j m] with p e b m
  by_cases x : p ∈ ball (0:Space) R
  · rw [indicator_of_mem x] at e ⊢
    rw [← e]
    by_cases q : p ∈ closedBall (0:Space) P
    · rw [indicator_of_mem q]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left b (by positivity))
    simp [m q]
  rw [indicator_of_notMem x]
  exact bot_le

theorem density_law (r : Measurement d) (i : Fin 4) (t : ℝ) (a : Space) :
    SI.phase (r.system.u i) t a ≤ ceilingLaw (b.P.A+10*b.N) L :=
  ceiling_measure (u:=r.cells t (SI.light⁻¹ • a)) (r.thermal.density i t a)
    (Filter.Eventually.mono (r.traces.box t _) fun _ h => h.2) (r.traces.support t _)

def BirthBound (b : Family J x (Spatial.chargeUnit ε) M 10) (L N Q : ℝ) :=
  0 ≤ N ∧ L ≤ Q ∧ ∀ u : Cell, Packed b.P (b.P.A+10*b.N) L u →
    (∀ᵐ p ∂Species.μ, rawLaw v.a.p b.P u p ≤ N) ∧
    ∀ᵐ p ∂Species.μ, p.2 ∉ closedBall (0:Space) Q → rawLaw v.a.p b.P u p = 0

theorem birth_bound (b : Family J x (Spatial.chargeUnit ε) M 10) (L : ℝ) :
    ∃ N Q, BirthBound b L N Q := by
  obtain ⟨N,m,n⟩ := Column.raw_amplitude b.P _ L v.a.p b.box
  obtain ⟨Q,j,h⟩ := Planar.Kinetic.raw_support b.P _ L b.box v.a.p
  exact ⟨N,Q,m,j,fun z c => ⟨(n z c).mono fun _ w => (le_abs_self _).trans w,h z c⟩⟩

theorem production_law {N Q : ℝ} (r : Measurement d) (a : BirthBound b L N Q)
    (i : Fin 4) (t : ℝ) (x : Space) :
    sourceSlice (r.system.u i) t x ≤ ceilingLaw N Q := by
  let z := SI.light⁻¹ • x
  have h : Packed b.P (b.P.A+10*b.N) L (r.cells t z) :=
    ⟨b.box,r.traces.box _ _,r.traces.fuel _ _,r.traces.support _ _⟩
  exact ceiling_measure (u:=rawLaw v.a.p b.P (r.cells t z)) (r.thermal.source i t x)
    (a.2.2 _ h).1 (a.2.2 _ h).2

end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

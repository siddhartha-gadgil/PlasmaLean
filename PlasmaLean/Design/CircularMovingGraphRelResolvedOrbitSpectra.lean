/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitVisitors
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSizeSpeed

/-! # Momentum radii throughout the protected thermal burn -/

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


open Gross.Tree.Kinetic

namespace Orbit

variable {A D U : Set Space} {B : Space → Space} {k : Collar B}
    {K C P : ℝ} {i : Fin 4} {R : Measure Book} {r : Measurement d}

open Rel.Kernel Rel.Kernel.Local Rel.Transfer
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

theorem cap_of_kinetic {m m₀ K : ℝ} {μ : Measure Space}
    (a : 0 < m) (b : m ≤ m₀) (u : 0 ≤ P)
    (h : K * (2*m₀+K) ≤ P^2)
    (e : ∀ᵐ p ∂μ, shellK m p ≤ K) :
    ∀ᵐ p ∂μ, ‖p‖ ≤ P := by
  filter_upwards [e] with p q
  apply (sq_le_sq₀ (norm_nonneg _) u).mp
  rw [shell_id (m:=m)]
  have z := shellK_nonneg m p
  exact (mul_le_mul q (by linarith only [q,b] : 2*m + shellK m p ≤ 2*m₀+K)
    (by linarith only [a,z]) (z.trans q)).trans h

/-- Support uses the hot component's 34 keV cutoff even at positive times. -/
theorem electron_radius (x : Zone v.a c 1) :
    Radius x (position .electron) 190 := by
  intro t ht
  rw [Gross.phase_eq x _ ht]
  apply Measure.ae_smul_measure
  change ∀ᵐ p ∂x.electrons ht, ‖p‖ ≤ (190:ℝ)
  apply cap_of_kinetic (K:=34) (by linarith only [mass_bounds.1])
    mass_bounds.2.1.le (by norm_num) (by norm_num)
  apply (ae_withDensity_iff
    (x.control.profile ht).window.smooth.continuous.measurable.ennreal_ofReal).mpr
  filter_upwards with p h
  by_contra! u
  apply h
  change ENNReal.ofReal (mix (x.control.u t) (v.a.p.low.density p)
    (v.a.p.high.density p)) = 0
  rw [v.sharp.1.cutoff p (by linarith only [u]),v.sharp.2.cutoff p u.le]
  simp [mix]

theorem deuteron_radius (x : Zone v.a c 1) :
    Radius x (position .deuterium) 27400 := by
  intro t ht
  rw [Gross.phase_eq x _ ht]
  apply Measure.ae_smul_measure
  change ∀ᵐ p ∂x.deuterons t, ‖p‖ ≤ (27400:ℝ)
  exact cap_of_kinetic (by norm_num [restEnergy,Bosch.D]) le_rfl (by norm_num)
    (by norm_num [restEnergy,Bosch.D])
    (survivorLaw_support v.a.ht (by norm_num [Bosch.D]) Collision.masses.1 (x.d.du _ ht).1)

theorem triton_radius (x : Zone v.a c 1) :
    Radius x (position .tritium) 33600 := by
  intro t ht
  rw [Gross.phase_eq x _ ht]
  apply Measure.ae_smul_measure
  change ∀ᵐ p ∂x.tritons t, ‖p‖ ≤ (33600:ℝ)
  exact cap_of_kinetic (by norm_num [restEnergy,Bosch.Tm]) le_rfl (by norm_num)
    (by norm_num [restEnergy,Bosch.Tm])
    (survivorLaw_support v.a.ht (by norm_num [Bosch.Tm]) Collision.masses.2.1 (x.d.dv _ ht).1)

/-- Momentum label in keV/c. This radius depends on neither device
nor rate parameters. It is local to the undisturbed core. -/
def momentumRadius : PulseSpecies → ℝ
  | .deuterium => 27400
  | .tritium => 33600
  | .electron => 190

theorem momentum_pos (j : PulseSpecies) : 0 < momentumRadius j := by
  cases j <;> norm_num [momentumRadius]

theorem momentum_radius (x : Zone v.a c 1) (j : PulseSpecies) :
    Radius x (position j) (momentumRadius j) := by
  cases j
  · exact deuteron_radius x
  · exact triton_radius x
  · exact electron_radius x

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

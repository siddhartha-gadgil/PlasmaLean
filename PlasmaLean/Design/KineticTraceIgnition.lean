/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ReactingTraceArc
import Mathlib.Tactic

/-!
# Ignition of an arbitrarily prepared thermal distribution

The laboratory trace moment is radial on the relativistic mass shell,
even when the distribution is anisotropic. Its flux through a prescribed
surface differs from ordinary kinetic-energy flux. A test of scalar
static balance combines this moment with magnetic energy and the actual
boundary traction. The companion note derives the local balance and
supplies its integrated quantities on any regular fixed control volume.
-/

public section
noncomputable section
namespace PlasmaLean.Design.KineticTraceIgnition

open Filter Set MeasureTheory
open scoped Topology

/-- Relativistic trace of the lab momentum flux of one particle, in
energy units with rest energy M and kinetic energy K. -/
@[expose] def traceEnergy (M K : ℝ) : ℝ := K * (1 + M / (M + K))

/-- Ordinary kinetic-energy and momentum-trace flux differ by an exact
relativistic energy defect. -/
theorem trace_defect {M K : ℝ} (m : 0 < M) (k : 0 ≤ K) :
    traceEnergy M K = 2 * K - K ^ 2 / (M + K) := by
  unfold traceEnergy
  field_simp [show M + K ≠ 0 by positivity]
  ring

/-- Differentiation in energy gives the electric-work factor multiplying
the particle velocity in the momentum derivative. -/
theorem trace_derivative {M K : ℝ} (m : 0 < M) (k : 0 ≤ K) :
    HasDerivAt (traceEnergy M) (1 + (M / (M + K)) ^ 2) K := by
  have den : M + K ≠ 0 := by positivity
  have inv := (hasDerivAt_const K M).div ((hasDerivAt_id K).const_add M) den
  have h := (hasDerivAt_id K).mul (inv.const_add 1)
  convert! h using 1
  simp only [id_eq, Pi.div_apply]
  field_simp
  ring

/-- Any signed outward trace flux at zero net ordinary heat is bounded
by the incident one-way heat. This also permits energy-dependent returns. -/
theorem zero_heat_bound {qin qout traceIn traceOut : ℝ} (net : qin = qout)
    (inside : traceIn ∈ Icc qin (2 * qin)) (outside : traceOut ∈ Icc qout (2 * qout)) :
    |traceOut - traceIn| ≤ qout :=
  abs_le.mpr ⟨by linarith only [net, inside.2, outside.1],
    by linarith only [net, inside.1, outside.2]⟩

/-- Two outgoing unit particle fluxes with energies a±d and two incoming
ones at energy a have equal total count and heat. Strict concavity of
the actual relativistic trace gives a negative net outward trace flux. -/
theorem split_beam {M a d : ℝ} (mass : 0 < M) (spread : 0 < d) (inside : d < a) :
    (a - d) + (a + d) = 2 * a ∧
    traceEnergy M (a - d) + traceEnergy M (a + d) - 2 * traceEnergy M a =
      -(2 * M ^ 2 * d ^ 2) / ((M + a) * (M + a - d) * (M + a + d)) ∧
    traceEnergy M (a - d) + traceEnergy M (a + d) < 2 * traceEnergy M a := by
  have h₁ : 0 < M + a - d := by linarith
  have h₂ : 0 < M + a := by linarith
  have h₃ : 0 < M + a + d := by linarith
  have h : traceEnergy M (a - d) + traceEnergy M (a + d) - 2 * traceEnergy M a =
      -(2 * M ^ 2 * d ^ 2) / ((M + a) * (M + a - d) * (M + a + d)) := by
    unfold traceEnergy
    rw [← add_sub_assoc, ← add_assoc M a d]
    field_simp
    ring
  refine ⟨by ring, h, ?_⟩
  have neg : -(2 * M ^ 2 * d ^ 2) / ((M + a) * (M + a - d) * (M + a + d)) < 0 := by
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  linarith

/-- The cumulative kinetic, magnetic and traction readings determine
the change of the scalar static virial at every prefix. All fluxes
and work here are signed; a positive trace source raises the virial. -/
theorem prefix_identity {T₀ T₁ G₀ G₁ W₀ W₁ V₀ V₁ events work other outward : ℝ}
    (before : V₀ = T₀ + G₀ - W₀) (after : V₁ = T₁ + G₁ - W₁)
    (kinetic : T₁ - T₀ = events + work + other - outward) :
    V₁ - V₀ = events + work + other - outward + (G₁ - G₀) - (W₁ - W₀) := by
  linarith

/-- A negative per-event thermal source needs a compensating signed
credit at least as large as the cumulative reaction trace. -/
theorem thermal_reserve {change response credit debit : ℝ}
    (balance : change = response + credit) (burn : response ≤ -debit) :
    change = 0 → debit ≤ credit := by intro h; linarith

/-- Including the newly retained charged products reverses the required
direction of the compensation. -/
theorem charged_reserve {change response credit gain : ℝ}
    (balance : change = response + credit) (burn : gain ≤ response) :
    change = 0 → gain ≤ -credit := by intro h; linarith

/-- Bulk electric work on the selected trace can be expressed through
Maxwell storage, total Poynting export, current of omitted species, and
a cubic-velocity correction. The selected population may omit fast ash. -/
theorem maxwell_credit {traceWork selectedWork allWork omittedWork cubicWork
    electric magnetic poynting : ℝ}
    (trace : traceWork = 2 * selectedWork - cubicWork)
    (current : allWork = selectedWork + omittedWork)
    (field : electric + magnetic = -allWork - poynting) :
    traceWork + magnetic =
      -cubicWork - 2 * omittedWork - 2 * poynting - 2 * electric - magnetic := by linarith

/-- The interval identity can instead use ordinary energy-conserving collision
laws and the measured change of the relativistic defect. Each selected
particle contributes K²/(M+K) to that nonnegative stock. -/
theorem energy_virial {virial trace kinetic defect magnetic traction events other
    discharge selectedWork omittedWork electric poynting : ℝ}
    (observed : virial = trace + magnetic - traction)
    (spectrum : trace = 2 * kinetic - defect)
    (particles : kinetic = events + other - discharge + selectedWork)
    (field : electric + magnetic = -(selectedWork + omittedWork) - poynting) :
    virial = 2 * events - defect + 2 * other - 2 * discharge - 2 * omittedWork -
      2 * poynting - 2 * electric - magnetic - traction := by linarith

/-- If no other channel supplies energy or traction, the initial relativistic
defect is a finite resource for a thermal-only pulse. Conservation of ordinary
kinetic energy in collisions is sufficient for the preceding identity. -/
theorem defect_resource {burn initial final electric magnetic change : ℝ}
    (last : 0 ≤ final) (e : 0 ≤ electric) (b : 0 ≤ magnetic)
    (static : change = 0)
    (account : change ≤ -2 * burn - (final - initial) - 2 * electric - magnetic) :
    2 * burn ≤ initial := by linarith

/-- Starting with zero electric energy and a flux-protected harmonic field,
increased electromagnetic storage tightens the thermal-depletion test. -/
theorem closed_thermal_deficit {change burn credit electric magnetic : ℝ}
    (e : 0 ≤ electric) (b : 0 ≤ magnetic) (shortfall : credit < burn)
    (budget : change ≤ -burn + credit - 2 * electric - magnetic) :
    change < 0 := by linarith

/-- A nonzero ignition derivative excludes static scalar snapshots on a
whole right-hand neighborhood at any fixed size with right differentiability. -/
theorem ignition_excludes {V : ℝ → ℝ} {rate : ℝ}
    (zero : V 0 = 0) (der : HasDerivWithinAt V rate (Ici 0) 0) (source : rate ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), V t ≠ 0 := by
  rcases lt_or_gt_of_ne source with negative | positive
  · have gap := IgnitionForceBalance.positive_linear_gap (F := fun t => -V t)
      (by simp [zero]) der.neg (neg_pos.mpr negative)
    filter_upwards [gap] with t ht
    simpa using (show V t < 0 by linarith only [ht]).ne
  · have gap := IgnitionForceBalance.positive_linear_gap zero der positive
    filter_upwards [gap] with t ht
    exact (show 0 < V t by linarith only [ht]).ne'

/-- Rate examples per cubic metre of participating hot volume at the
N-333 uniform lower reaction rate; trace powers are W/m³. -/
theorem nominal_rate_thresholds {rate : ℝ} (burn : 0.0080 * 5e19 ≤ rate) :
    1025 < 15.9984 * 1.602176634e-16 * rate ∧
    132100 < 2062 * 1.602176634e-16 * rate := by constructor <;> linarith

/-- The protected 1.5-second event fraction gives prefix compensation
requirements in J/m³ even for arbitrary spatial or angular fuel profiles
whose measured cumulative event density meets this same lower bound. -/
theorem nominal_gate_thresholds {events : ℝ} (burn : 0.0121 * 5e19 ≤ events) :
    1550 < 15.9984 * 1.602176634e-16 * events ∧
    199800 < 2062 * 1.602176634e-16 * events := by constructor <;> linarith

end PlasmaLean.Design.KineticTraceIgnition

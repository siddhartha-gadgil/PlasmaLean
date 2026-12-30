/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticRapidFraction

/-! # Uniform pricing of ordinary scattering below the transition rate -/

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

variable {V Δ : ℝ} {H : Set Space}
open Gross.Tree.Kinetic.Joint

namespace Magnetic

variable {m : Mask k} {ℓ ρ : ℝ}

variable {L₀ M₀ t : ℝ} {j : PulseSpecies}

namespace Rapid


def ordinary (b : Family J x (Spatial.chargeUnit ε) M 10) (k : Collar B)
    (j : PulseSpecies) (H : Set Space) (P V M₀ L₀ : ℝ) :=
  |3 * M₀ * L₀ / Gross.initial H j| *
    ((entryDensity b (position j)).toReal + |diffusion x k (position j) L₀| +
      |drift x k (position j) P V L₀|)

theorem ordinary_le (b : Family J x (Spatial.chargeUnit ε) M 10) (k : Collar B)
    (j : PulseSpecies) (H : Set Space) (P V M₀ L₀ : ℝ) (l : 1 ≤ ℓ) (a : t ∈ Icc (0:ℝ) 1) :
    fractionBound b k j H P V M₀ L₀ t ℓ ≤ ordinary b k j H P V M₀ L₀ / ℓ := by
  have p := zero_lt_one.trans_le l
  unfold fractionBound ordinary
  refine (le_abs_self _).trans ?_
  rw [abs_mul,pow_two,← div_div,← add_div,abs_div _ ℓ,abs_of_pos p,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ p.le
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans ?_) ?_)
  · rw [abs_of_nonneg ENNReal.toReal_nonneg,abs_mul,abs_of_nonneg a.1]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) a.2)
  rw [abs_div,abs_of_pos p]
  exact div_le_self (abs_nonneg _) l

def reduction (t : ℝ) := Real.sqrt (max 1 t)

theorem one_le_reduction (t : ℝ) : 1 ≤ reduction t :=
  (Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (le_max_left _ _)))

theorem shrinking (t : ℝ) (l : 0 < ℓ) (p : 0 < L₀) :
    L₀ / (reduction t * ℓ) ≤ L₀ / ℓ :=
  div_le_div_of_nonneg_left p.le l (le_mul_of_one_le_left l.le (one_le_reduction t))

end Rapid

end Magnetic

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

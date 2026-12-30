/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableCeiling

/-! # The physical denominator on the same thermal path law -/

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

variable {T : Set Space} {j : PulseSpecies}

theorem resident_mass (h : d.Preserved y r.cells) (obs : ObservationDomain v W w Λ A D)
    (g : Gross.Tree.Kinetic.Process D r.system (position j) R)
    (me : MeasurableSet T) (vol : 0 < volume.real T)
    (sh : expand Λ T ⊆ shieldInner v W w Λ) :
    R.real (Crossing.residents (Gross.region T (SI.light*Λ)) 0) =
      (SI.light*Λ)^3 * Gross.initial T j := by
  have l := mul_pos light_pos d.length
  have m : MeasurableSet (Gross.region T (SI.light*Λ)) := by
    rw [Gross.region,Dilation.scaled_region l]
    exact me.preimage (show Measurable (Dilation.back (SI.light*Λ)) by
      unfold Dilation.back; fun_prop)
  rw [measureReal_def,r.residents_at_zero h obs m (physical_region d.length sh) j g,
    r.launch_population h me sh,ENNReal.toReal_ofReal
      (mul_nonneg (pow_pos l 3).le (Gross.initial_pos vol j).le)]

theorem resident_positive (h : d.Preserved y r.cells) (obs : ObservationDomain v W w Λ A D)
    (g : Gross.Tree.Kinetic.Process D r.system (position j) R)
    (me : MeasurableSet T) (vol : 0 < volume.real T)
    (sh : expand Λ T ⊆ shieldInner v W w Λ) :
    0 < R.real (Crossing.residents (Gross.region T (SI.light*Λ)) 0) := by
  rw [resident_mass h obs g me vol sh]
  exact mul_pos (pow_pos (mul_pos light_pos d.length) 3) (Gross.initial_pos vol j)

theorem fraction_le (h : d.Preserved y r.cells) (obs : ObservationDomain v W w Λ A D)
    (g : Gross.Tree.Kinetic.Process D r.system (position j) R)
    (me : MeasurableSet T) (vol : 0 < volume.real T)
    (sh : expand Λ T ⊆ shieldInner v W w Λ) {E : Set Book} {X Y : ℝ}
    (bound : R.real E ≤ (SI.light*Λ) * X + (SI.light*Λ)^2 * Y) :
    R.real E / R.real (Crossing.residents (Gross.region T (SI.light*Λ)) 0) ≤
      (X / (SI.light*Λ)^2 + Y / (SI.light*Λ)) / Gross.initial T j := by
  have l := mul_pos light_pos d.length
  have p := Gross.initial_pos vol j
  rw [resident_mass h obs g me vol sh]
  refine (div_le_div_of_nonneg_right bound (mul_pos (pow_pos l 3) p).le).trans_eq ?_
  field_simp

end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

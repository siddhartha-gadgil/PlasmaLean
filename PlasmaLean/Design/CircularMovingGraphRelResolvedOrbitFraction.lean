/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitGeometry

/-! # Magnetic contact counted against the initial population of an enclosed cell -/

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

variable {V : Set Space} {j : PulseSpecies} {s M₀ : ℝ}

/-- Fraction in units of the initial stock in a prescribed reference
cell. The numerator counts all initially live paths touching U, even
those coming from the exterior of V, and charges each path only once. -/
def Fraction (R : Measure Book) (U V : Set Space) (ℓ f : ℝ) : Prop :=
  R (targets U ℓ 0) ≤ ENNReal.ofReal f * R (Crossing.residents (Gross.region V ℓ) 0)

theorem Access.relative (a : Access k U (SI.light*Λ) j s M₀ R)
    (h : Measured r y K C) (obs : ObservationDomain v W w Λ A D)
    (law : Gross.Tree.Kinetic.Process D r.system (position j) R)
    (ma : MeasurableSet V) (pv : 0 < volume.real V)
    (sh : expand Λ V ⊆ shieldInner v W w Λ) (u : 0 ≤ M₀) (p : 0 ≤ s) :
    Fraction R U V (SI.light*Λ) (M₀*s / volume.real V) := by
  have l := mul_pos light_pos d.length
  have m : MeasurableSet (Gross.region V (SI.light*Λ)) := by
    rw [Gross.region,Dilation.scaled_region l]
    exact ma.preimage (show Continuous (Dilation.back (SI.light*Λ)) by
      unfold Dilation.back; fun_prop).measurable
  unfold Fraction
  rw [r.residents_at_zero h.preserved obs m (physical_region d.length sh) j law,
    r.launch_population h.preserved ma sh,Gross.initial,
    ← ENNReal.ofReal_mul (by positivity)]
  apply a.initial.trans
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by field_simp)

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

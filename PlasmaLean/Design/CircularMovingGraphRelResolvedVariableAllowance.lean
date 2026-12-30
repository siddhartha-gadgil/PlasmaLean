/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableAllStrengths
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableRapidFaces

/-! # A uniform pressure contact estimate retaining inverse square root improvement -/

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

variable {ℓ a₀ N Q H₀ G : ℝ}

namespace Interface
variable {O : Set Space}


open Rapid

/-- The inverse root improves the causal estimate as soon as the
species' angular strength exceeds one in the reference kinetic units. -/
def allowance (C ℓ α : ℝ) := C / ℓ / Real.sqrt (max 1 α)

theorem allowance_mono {A B : ℝ} (l : 0 < ℓ) (h : A ≤ B) (t : ℝ) :
    allowance A ℓ t ≤ allowance B ℓ t :=
  div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h l.le) (Real.sqrt_nonneg _)

theorem combined_le {P Q t : ℝ} (pq : 0 ≤ Q) (p : 1 ≤ t) :
    combinedPrice P Q t ≤ (P+Q)/Real.sqrt t := by
  rw [combinedPrice,add_div]
  have l := Real.one_le_sqrt.mpr p
  exact add_le_add le_rfl (div_le_div_of_nonneg_left pq (zero_lt_one.trans_le l)
    (le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr l)))

theorem to_allowance {P Q t D : ℝ} (pq : 0 ≤ Q) (p : 1 ≤ t)
    (l : 0 < ℓ) (d : 0 < D) :
    combinedPrice P Q t / (ℓ*D) ≤ allowance ((P+Q)/D) ℓ t := by
  refine (div_le_div_of_nonneg_right (combined_le pq p) (mul_pos l d).le).trans_eq ?_
  rw [allowance,max_eq_right p]
  ring

theorem single_le_faceCount (v : Device τ β) (R : Fin 4 → Measure Book) (ℓ : ℝ) (i : Fin 4) :
    (R i).real (reaching (faces v) ℓ) ≤ faceCount v R ℓ :=
  Finset.single_le_sum (f:=fun i => (R i).real (reaching (faces v) ℓ))
    (fun _ _ => measureReal_nonneg) (Finset.mem_univ i)

end Interface
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

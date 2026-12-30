/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableCap

/-! # Explicit angular costs per unit physical shell volume -/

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

theorem zeroth_ceiling (r : Measurement d) (reg : Cuts.Regular D) (m : MeasurableSet A) (i : Fin 4) :
    total D r.system A i 0 ≤ volume.real (A ∩ D) * powerCap (b.P.A+10*b.N) L 0 := by
  have j : keep A (weighted r.system i 0) = Occupation.display A (Occupation.power 0) := by
    funext z
    by_cases k : z.2.1 ∈ A <;> simp [keep,Occupation.Variable.weighted,k,Occupation.display,Occupation.power]
  rw [Occupation.Variable.total,j]
  exact sweep_real r reg m i (by decide)

theorem first_ceiling (r : Measurement d) (reg : Cuts.Regular D) (m : MeasurableSet A)
    (i : Fin 4) (a : 0 ≤ α i.castSucc.castSucc) :
    total D r.system A i 1 ≤ volume.real (A ∩ D) *
      (α i.castSucc.castSucc * powerCap (b.P.A+10*b.N) L 2) := by
  have j : keep A (weighted r.system i 1) = (fun z =>
      α i.castSucc.castSucc * Occupation.display A (Occupation.power 2) z) := by
    funext z
    by_cases k : z.2.1 ∈ A
    · simp only [keep,Occupation.Variable.weighted,k,one_ne_zero,↓reduceIte,pow_one,Occupation.display,indicator_of_mem]
      exact Occupation.linear r i z
    simp [keep,k,Occupation.display]
  rw [Occupation.Variable.total,j,integral_const_mul,mul_left_comm (volume.real _)]
  exact mul_le_mul_of_nonneg_left (sweep_real r reg m i (by decide)) a

theorem second_ceiling (r : Measurement d) (reg : Cuts.Regular D) (m : MeasurableSet A)
    (i : Fin 4) (a : 0 ≤ α i.castSucc.castSucc) :
    total D r.system A i 2 ≤ volume.real (A ∩ D) *
      (α i.castSucc.castSucc * powerCap (b.P.A+10*b.N) L 1) := by
  have j : keep A (weighted r.system i 2) = (fun z =>
      α i.castSucc.castSucc * Occupation.display A (Occupation.power 1) z) := by
    funext z
    by_cases k : z.2.1 ∈ A
    · norm_num [keep,Occupation.Variable.weighted,k,Occupation.display]
      exact Occupation.quadratic r i z
    simp [keep,k,Occupation.display]
  rw [Occupation.Variable.total,j,integral_const_mul,mul_left_comm (volume.real _)]
  exact mul_le_mul_of_nonneg_left (sweep_real r reg m i (by decide)) a

def motionDensity (k : Collar B) (ℓ : ℝ) (i : Fin 4) (P V ρ α N L : ℝ) :=
  baseline k ℓ i P V ρ * powerCap N L 0 +
  angular k ℓ i ρ * (α * powerCap N L 2) +
  variance k ℓ i ρ * (α * powerCap N L 1)

theorem motion_upper (r : Measurement d) (reg : Cuts.Regular D) {ℓ : ℝ} (l : 0 < ℓ)
    (p : 0 ≤ P) (v : 0 ≤ V) (w : 0 < ρ) (k : Collar B)
    (i : Fin 4) (a : 0 ≤ α i.castSucc.castSucc) :
    motionCost k ℓ D r.system i P V ρ ≤ volume.real (shell k ℓ ρ ∩ D) *
      motionDensity k ℓ i P V ρ (α i.castSucc.castSucc) (b.P.A+10*b.N) L := by
  have b₀ : 0 ≤ baseline k ℓ i P V ρ :=
    mul_nonneg (by positivity) (geometric_nonneg k i l p v w)
  have b₁ : 0 ≤ angular k ℓ i ρ := by
    have := gain_nonneg k ℓ i
    unfold angular
    positivity
  have b₂ : 0 ≤ variance k ℓ i ρ := by unfold variance; positivity
  have m := shell_meas k ℓ ρ
  exact (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (zeroth_ceiling r reg m i) b₀)
    (mul_le_mul_of_nonneg_left (first_ceiling r reg m i a) b₁))
    (mul_le_mul_of_nonneg_left (second_ceiling r reg m i a) b₂)).trans_eq
      (by unfold motionDensity; ring)

end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

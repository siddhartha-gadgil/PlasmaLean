/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOccupationReal

/-! # Cancellation of the singular collision rate against angular increments -/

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
namespace Occupation
variable {D : Set Space} {i : Fin 4} {G : Space → ℝ≥0∞} {g : Space → ℝ}

variable (r : Measurement d)

theorem linear (i : Fin 4) (s : Gross.Tree.Kinetic.State) :
    frequency r.system i s * ‖s.2.2‖ = α i.castSucc.castSucc * power 2 s.2.2 := by
  simp only [frequency,r.rate_eq,power]
  by_cases z : ‖s.2.2‖ = 0
  · simp [z]
  field_simp

theorem quadratic (i : Fin 4) (s : Gross.Tree.Kinetic.State) :
    frequency r.system i s * ‖s.2.2‖^2 = α i.castSucc.castSucc * power 1 s.2.2 := by
  simp only [frequency,r.rate_eq,power]
  by_cases z : ‖s.2.2‖ = 0
  · simp [z]
  field_simp

def charge {W : Set Space} (syst : SI.System W) (A : Set Space) (i : Fin 4)
    (b₀ b₁ b₂ : ℝ) (s : Gross.Tree.Kinetic.State) :=
  if s.2.1 ∈ A then b₀ + b₁ * (frequency syst i s * ‖s.2.2‖) +
    b₂ * (frequency syst i s * ‖s.2.2‖^2) else 0

/-- The protected per-volume cost depends on the homogeneous run,
species and scattering coefficient but not the length of the device. -/
def cost {k : Preparation} {c : ℝ} (x : Zone k c 1) (i : Fin 4)
    (a b₀ b₁ b₂ : ℝ) :=
  b₀ * amount x i 0 + b₁ * (a * amount x i 2) + b₂ * (a * amount x i 1)

theorem charge_eq (A : Set Space) (i : Fin 4) (b₀ b₁ b₂ : ℝ) :
    charge r.system A i b₀ b₁ b₂ = (fun s =>
      b₀ * display A (power 0) s + (b₁ * α i.castSucc.castSucc) * display A (power 2) s +
        (b₂ * α i.castSucc.castSucc) * display A (power 1) s) := by
  funext s
  by_cases u : s.2.1 ∈ A
  · rw [charge,ite_eq_left u,linear r,quadratic r]
    simp [display,u,power,mul_assoc]
  simp [charge,display,u]

end Occupation

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

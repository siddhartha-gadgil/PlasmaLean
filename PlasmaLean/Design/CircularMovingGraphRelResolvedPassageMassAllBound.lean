/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassAllFast

/-! # A single absolute rate envelope for a chosen magnetic collar -/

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

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

variable {B : Space → Space} {k : Collar B} {U : Set Space}
    {t K C M₀ L₀ : ℝ} {R : Measure Book} {r : Measurement d}

def rateCost (b : Family J x (Spatial.chargeUnit ε) M 10) (k : Collar B) (i : Fin 4)
    (M₀ L₀ : ℝ) :=
  max (3*M₀*span k i (radius b i) * slowCost b k i) (3*M₀*L₀*Rapid.density b i)

theorem upper (s : Magnetic.Ready k v ε W U M₀ w Λ b) (h : Measured r y K C)
    (obs : ObservationDomain v W w Λ A D)
    (g : Gross.Tree.Kinetic.Process D r.system i R)
    (l : 1 ≤ SI.light*Λ) (a : 0 ≤ α i.castSucc.castSucc)
    (p : 0 < L₀) (f : Rapid.Fits k L₀ (SI.light*Λ))
    (e : Rapid.Ready k i (radius b i) L₀) :
    R.real (reaching U (SI.light*Λ)) ≤
      rateCost b k i M₀ L₀ / Real.sqrt (max 1 (α i.castSucc.castSucc)) * (SI.light*Λ)^2 := by
  rcases le_total (α i.castSucc.castSucc) 1 with t|t
  · rw [max_eq_left t,Real.sqrt_one,div_one]
    exact (slow_upper s h obs g l ⟨a,t⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  rw [max_eq_right t]
  exact (fast_upper s h obs g l t p f e).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _)
      (Real.sqrt_nonneg _)) (sq_nonneg _))

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

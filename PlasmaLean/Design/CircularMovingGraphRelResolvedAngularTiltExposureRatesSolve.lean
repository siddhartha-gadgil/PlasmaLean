/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesWeight

/-! # A weighted radial primitive for the slow species -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure


namespace Rates
variable (a : Rates)
  {X Y : ℝ → Species.Phase → ℝ} {y T η γ R : ℝ} {Q : ℝ → ℝ}

open Rel.Mild.Pulse.Retarded.Tilt
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic

variable (κ : Fin 6 → ℝ)

def solve (d a : ℝ) (X : ℝ → Species.Phase → ℝ) :=
  primitive (X * growth κ a d) * growth κ (-a) d

theorem solution (h : Radial X) (d a : ℝ) :
    Radial (Rates.solve κ d a X) := grow κ (grow κ h a d).primitive (-a) d

theorem solve_start (d a : ℝ) (X : ℝ → Species.Phase → ℝ) (z : Species.Phase) :
    solve κ d a X 0 z = 0 := by simp [solve,primitive]

theorem solve_support (d a : ℝ) (s : ℝ) (z : Species.Phase)
    (h : ∀ t, X t z = 0) : solve κ d a X s z = 0 := by
  simp [solve,primitive,h]

theorem solve_deriv (h : Radial X) (d a s : ℝ) (z : Species.Phase) :
    deriv (fun t => solve κ d a X t z) s =
      X s z - a * weight κ d z * solve κ d a X s z := by
  have c := ((grow κ h a d).time z).continuous
  have l := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 s)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have v : HasDerivAt (fun t => growth κ (-a) d t z)
      (growth κ (-a) d s z * (-a * weight κ d z)) s := by
    simpa only [growth,id_eq,mul_one] using
      ((hasDerivAt_id s).const_mul (-a * weight κ d z)).exp
  have b : growth κ a d s z * growth κ (-a) d s z = 1 := by
    rw [growth,growth,← Real.exp_add,neg_mul,neg_mul,add_neg_cancel,Real.exp_zero]
  change deriv (fun t => primitive (X * growth κ a d) t z * growth κ (-a) d t z) s = _
  erw [(l.mul v).deriv]
  change X s z * growth κ a d s z * growth κ (-a) d s z +
      primitive (X * growth κ a d) s z * (growth κ (-a) d s z * (-a * weight κ d z)) =
    X s z - a * weight κ d z * (primitive (X * growth κ a d) s z * growth κ (-a) d s z)
  rw [mul_assoc,b]
  ring

end Rates


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

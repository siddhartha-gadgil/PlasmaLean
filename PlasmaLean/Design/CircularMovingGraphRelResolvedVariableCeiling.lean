/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableIncoming

/-! # Moving-field contacts paid entirely by fixed data and the physical shell volume -/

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

def errorTerm (k : Collar B) (V ρ η ζ ξ G H t : ℝ) :=
  (5*k.A/(2*ρ)) * Real.sqrt (10 * speedFactor V * energyBudget η ζ ξ) *
    Real.sqrt (G * (t * H))

def changing (b : Family J x (Spatial.chargeUnit ε) M 10) (k : Collar B)
    (ℓ : ℝ) (i : Fin 4) (L V ρ α N Q η ζ ξ t : ℝ) :=
  t * entryCap (b.P.A+10*b.N) L N Q +
    (t * motionDensity k ℓ i L V ρ α (b.P.A+10*b.N) L +
      errorTerm k V ρ η ζ ξ (10^20 * phaseCap b.P b.N L) (powerCap (b.P.A+10*b.N) L 0) t)

theorem error_ceiling (r : Measurement d) (reg : Cuts.Regular D)
    (k : Collar B) (i : Fin 4) (ℓ V η ζ ξ : ℝ) (w : 0 < ρ) :
    budgetCost k ℓ D r.system i V ρ η ζ ξ (10^20 * phaseCap b.P b.N L) ≤
      errorTerm k V ρ η ζ ξ (10^20 * phaseCap b.P b.N L)
        (powerCap (b.P.A+10*b.N) L 0) (volume.real (shell k ℓ ρ ∩ D)) := by
  have p := k.nonnegA
  have q := (number_nonneg r.system i (0,0)).trans (uniform_number r i (0,0))
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (zeroth_ceiling r reg (shell_meas k ℓ ρ) i) q)) (by positivity)

/-- The entire observed law has the same physical momentum cap L.
Later births inherit it from the occupation measure, without using
a stationary region or extending the momentum ceiling of the model. -/
theorem moving_ceiling (h : ExactFields r K) (t : r.Bulk η ζ Θ)
    (s : Smooth k) (c : IsCompact (closure k.Ω)) (u : U ⊆ k.sheet)
    (obs : ObservationDomain v W w Λ A D) (g : Gross.Tree.Kinetic.Process D r.system i R)
    (p : 0 ≤ L) (d₀ : 0 ≤ V) (v₀ : Speed i L V)
    (n : Window k i (SI.light*Λ) L ρ) (q : 0 ≤ α i.castSucc.castSucc)
    (a : launchCost r k D ρ ξ) {N Q : ℝ} (j : BirthBound b L N Q) :
    R.real (reaching U (SI.light*Λ)) ≤
      changing b k (SI.light*Λ) i L V ρ (α i.castSucc.castSucc) N Q η ζ ξ
        (volume.real (shell k (SI.light*Λ) ρ ∩ D)) := by
  have e : r.system.E 0 = 0 := by
    funext x
    exact (h.fixed 0 x (Or.inl rfl)).1
  have l := mul_pos light_pos d.length
  have q₀ : ∀ z, 0 ≤ frequency r.system i z := by
    intro z
    rw [frequency,r.rate_eq]
    positivity
  have o := actual_zone r obs.regular i k (SI.light*Λ)
  have z := occupied_entry obs.regular g (closed_zone k _ _) o
  have m := moving_budget obs.regular s c u g l p d₀ v₀ n
    (ae_of_all _ q₀) z o (inter_subset_right.trans (subset_closure.trans obs.sub))
    e t.electric t.magnetic a (ae_of_all _ (uniform_number r i))
  exact m.trans (add_le_add (incoming_ceiling r j obs.regular (shell_meas k _ _) i g)
    (add_le_add (motion_upper r obs.regular l p d₀ n.1 k i q)
      (error_ceiling r obs.regular k i _ V η ζ ξ n.1)))

end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

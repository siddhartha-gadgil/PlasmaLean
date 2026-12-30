/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableDevice
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatSpeed
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPerformance
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMeasured

/-! # Moving-field contact on the measured balanced pulse -/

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

theorem uniform_number (r : Measurement d) (i : Fin 4) (z : ℝ × Space) :
    number r.system i z ≤ 10^20 * phaseCap b.P b.N L := by
  change (r.system.u i).number z.1 z.2 ≤ _
  rw [Operation.number r.thermal]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 10^20)
  unfold rawCount
  exact (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans
    ((Rel.Transfer.Window.species_norm i.castSucc.castSucc (Removal.Pair.phase r z.1 z.2)).trans
      (Removal.Pair.phase_bound r z.1 z.2)))

def launchCost (r : Measurement d) (k : Collar B) (D : Set Space) (ρ ξ : ℝ) : Prop :=
  SquareBound (shell k (SI.light*Λ) ρ ∩ D) (SI.light*Λ) ξ
    (r.system.B 0 - reference B (SI.light*Λ) (shell k (SI.light*Λ) ρ))

/-- The shell may extend into evolving plasma. The calibration enters
through the phase cap, launch error and the two mean-square budgets,
all on the same measured pulse. -/
theorem moving_measured (h : ExactFields r K) (t : r.Bulk η ζ Θ)
    (s : Smooth k) (c : IsCompact (closure k.Ω)) (u : U ⊆ k.sheet)
    (obs : ObservationDomain v W w Λ A D) (g : Gross.Tree.Kinetic.Process D r.system i R)
    (p : (r.system.u i).R ≤ P) (d₀ : 0 ≤ V) (v₀ : Speed i P V)
    (n : Window k i (SI.light*Λ) P ρ) (q : 0 ≤ α i.castSucc.castSucc)
    (a : launchCost r k D ρ ξ) :
    R.real (reaching U (SI.light*Λ)) ≤ R.real (arriving (shell k (SI.light*Λ) ρ)) +
      (motionCost k (SI.light*Λ) D r.system i P V ρ +
        budgetCost k (SI.light*Λ) D r.system i V ρ η ζ ξ (10^20 * phaseCap b.P b.N L)) := by
  have j : r.system.E 0 = 0 := by
    funext x
    exact (h.fixed 0 x (Or.inl rfl)).1
  have l := mul_pos light_pos d.length
  have q₀ : ∀ z, 0 ≤ frequency r.system i z := by
    intro z
    rw [frequency,r.rate_eq]
    positivity
  have j₀ := (incoming_inside obs.regular r.system i (by norm_num : (0:ℝ) ≤ 10)).mono
    fun _ y => chamber_cap k (SI.light*Λ) p y
  have j₁ := (occupied_inside obs.regular r.system i 0 10).mono
    fun _ y => chamber_cap k (SI.light*Λ) p y
  exact moving_budget obs.regular s c u g l ((r.system.u i).pos.le.trans p) d₀ v₀ n
    (ae_of_all _ q₀) j₀ j₁ (inter_subset_right.trans (subset_closure.trans obs.sub))
    j t.electric t.magnetic a (ae_of_all _ (uniform_number r i))

end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

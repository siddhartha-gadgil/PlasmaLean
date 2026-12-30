/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableLaunch

/-! # Calibrating the magnetic launch term without a matching assumption -/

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

theorem reference_bound (k : Collar B) (c : IsCompact (closure k.Ω)) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ z ∈ k.strip (k.δ/2), ‖B z‖ ≤ G := by
  have j := c.of_isClosed_subset (strip_closed k (k.δ/2))
    (show k.strip (k.δ/2) ⊆ closure k.Ω from fun _ p => p.1)
  obtain ⟨C,h⟩ := j.exists_bound_of_continuousOn
    (k.field.mono (k.strip_subset (half_lt_self k.positive)))
  exact ⟨|C|,abs_nonneg _,fun z p => (h z p).trans (le_abs_self _)⟩

def initialPrice (ε K G : ℝ) := (‖magneticUnit ε‖ * K + G)^2

theorem launch_calibrated (h : ExactFields r K) (reg : Cuts.Regular D)
    (n : Window k i (SI.light*Λ) P ρ) {G : ℝ}
    (a : ∀ z ∈ k.strip (k.δ/2), ‖B z‖ ≤ G) :
    launchCost r k D ρ
      (volume.real (shell k (SI.light*Λ) ρ ∩ D) *
        initialPrice ε K G / (SI.light*Λ)^2) := by
  unfold initialPrice
  apply launch_bound r reg n
  filter_upwards [ae_restrict_mem ((shell_meas k _ ρ).inter reg.op.measurableSet)] with z p
  exact (norm_sub_le _ _).trans (add_le_add (h.bound 0 z).2 (a _ (n.near p.1)))

theorem moving_calibrated (h : ExactFields r K) (t : r.Bulk η ζ Θ)
    (s : Smooth k) (c : IsCompact (closure k.Ω)) (u : U ⊆ k.sheet)
    (obs : ObservationDomain v W w Λ A D) (g : Gross.Tree.Kinetic.Process D r.system i R)
    (p : (r.system.u i).R ≤ P) (d₀ : 0 ≤ V) (v₀ : Speed i P V)
    (n : Window k i (SI.light*Λ) P ρ) (q : 0 ≤ α i.castSucc.castSucc)
    {G : ℝ} (a : ∀ z ∈ k.strip (k.δ/2), ‖B z‖ ≤ G) :
    R.real (reaching U (SI.light*Λ)) ≤ R.real (arriving (shell k (SI.light*Λ) ρ)) +
      (motionCost k (SI.light*Λ) D r.system i P V ρ +
        budgetCost k (SI.light*Λ) D r.system i V ρ η ζ
          (volume.real (shell k (SI.light*Λ) ρ ∩ D) * initialPrice ε K G / (SI.light*Λ)^2)
          (10^20 * phaseCap b.P b.N L)) :=
  moving_measured h t s c u obs g p d₀ v₀ n q (launch_calibrated h obs.regular n a)

end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

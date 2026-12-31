/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalObserved
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRefitImprovement
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureStationRealized

/-! # Common electric durations on a measured pulse -/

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

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {D U : Set Space} {i : Fin 4} {E P : Measure Book}
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i / t ^ 3)}

open Onset Angular Onset.Sensor Onset.Relaxation Onset.Relaxation.Refit
variable {a t C η γ ξ : ℝ}

/-- The fit reaches its optimum, outlasts the calibrated response and
has duration between two constants times the reciprocal clock. -/
def Compared (Y : ℝ → ℝ) (H η γ ξ K A B : ℝ) : Prop :=
  Longer Y H η γ ξ ∧ Band Y H η K K A B

/-- Every sensor looking across the selected rim sees the same
inverse-rate duration law. The lower bound is independent of the sensor,
the polarization, all rates, and the particular measured realization. -/
def Readings (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (r : Measurement d) (t η γ ξ A B : ℝ) : Prop :=
  let K := 1 + α 0 + α 2
  Compared (electricJoules d) (Onset.coefficient d₀ (α 0) (α 2)) η γ ξ K A B ∧
    ∀ D : Set Space, MeasurableSet D → Sensor.rim v w Λ t ⊆ D → D ⊆ expand Λ v.W →
    ∀ e : Space, ‖e‖ = 1 →
    Compared (measuredJoules d D e r) (Sensor.price D e (affine d₀ (α 0) (α 2))) η γ ξ K A B

theorem readings (d₀ : BalancedPulse b W S w Λ L F hi rate)
    {m : ℝ → ℝ} {c₂ : ℝ} (p : Polarized d₀ m c₂) (j : 0 < t)
    (e : 0 < η) (u : η < 1) (g : 0 < γ) (z : γ < 2 / (1 + η))
    (o : 0 < ξ) (h : ξ < η) :
    ∃ N > (0:ℝ), ∃ A > (0:ℝ), ∃ B > (0:ℝ),
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → N ≤ α 0 + α 2 →
      ∀ d : BalancedPulse b W S w Λ L F hi (fun i t => α i / t ^ 3), ∀ r : Measurement d,
        Readings d₀ r t η γ ξ A B := by
  have l := p.positive t j
  obtain ⟨N,pn,q⟩ := improvement d₀ l e u g z o h
  obtain ⟨R,_,A,c,k⟩ := Refit.all d₀ l e u
  refine ⟨max N R, pn.trans_le (le_max_left _ _), A, c.1, _, Refit.price_pos b w Λ L (m t) η, ?_⟩
  intro α n f d r
  obtain ⟨f₁,f₂⟩ := max_le_iff.mp f
  obtain ⟨q₁,q₂⟩ := q α n f₁ d r
  obtain ⟨k₁,k₂⟩ := k α n d r
  have b₀ := p.bounds t j univ (subset_univ _) (EuclideanSpace.single 0 1)
    (by simp) _ (n 0) _ (n 2)
  have c₀ := b₀.1.trans b₀.2.1
  have a₀ : m t * (intensity α) ^ 2 ≤ m t * (1 + α 0 + α 2) ^ 2 := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg (n 0) (n 2))
      (by linarith) 2) l.le
  have eq : Exposure.early R α = 1 + α 0 + α 2 := ite_eq_left (by linarith)
  rw [eq] at k₁ k₂
  refine ⟨⟨q₁ (a₀.trans c₀), k₁ c₀⟩, ?_⟩
  intro D dm sub dd a ha
  have b₁ := (p.bounds t j D sub a ha _ (n 0) _ (n 2)).1
  exact ⟨q₂ D dm dd a ha (a₀.trans b₁), k₂ D dm dd a ha b₁⟩

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

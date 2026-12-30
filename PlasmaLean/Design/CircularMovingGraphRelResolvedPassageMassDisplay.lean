/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassVelocity
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassagePatchData
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageFront

/-! # Even flow density for a transition through a magnetic patch -/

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

variable {B : Space → Space} {k : Collar B} {U V : Set Space} {r₀ : Patch k U}
    {t : ℝ} {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {N : ℝ}

def displayed (r₀ : Patch k U) (i : Fin 4) (ℓ t : ℝ) (ψ : ℝ → ℝ)
    (s : Gross.Tree.Kinetic.State) : ℝ :=
  let z := ℓ⁻¹ • s.2.1
  let p := s.2.2
  let g := r₀.m.localize k.h
  let n := Rapid.normal r₀.m
  r₀.η z * deriv ψ (g z) * Real.cos ((ℓ*Real.sqrt t)*g z) *
    (t * Rapid.weight i t p * ⟪p,n z⟫ * ⟪SI.speed i p,n z⟫) / (ℓ*Real.sqrt t)

theorem Stairs.cos_bound (b : Stairs ψ κ N) (a : ℝ) :
    ∀ᶠ m in atTop, ∀ z : ℝ, deriv (ψ m) z ≠ 0 → (1:ℝ)/2 ≤ Real.cos (a*z) := by
  have h : Continuous (fun y : ℝ => Real.cos (a*y)) := by fun_prop
  have u : ∀ᶠ z in 𝓝 (0:ℝ), (1:ℝ)/2 < Real.cos (a*z) :=
    h.continuousAt.eventually (lt_mem_nhds (by simp; norm_num))
  obtain ⟨δ,p,q⟩ := Metric.eventually_nhds_iff.mp u
  filter_upwards [b.limit.eventually (gt_mem_nhds p)] with m c z g
  have l : -κ m < z := by
    by_contra! n
    have e : IsLocalMin (ψ m) z := by
      filter_upwards with y
      rw [b.left _ _ n]
      exact (b.covers _ _).1
    exact g e.deriv_eq_zero
  have r : z < κ m := by
    by_contra! n
    have e : IsLocalMax (ψ m) z := by
      filter_upwards with y
      rw [b.right _ _ n]
      exact (b.covers _ _).2
    exact g e.deriv_eq_zero
  exact (q (y:=z) (by rw [Real.dist_eq,sub_zero]; exact (abs_lt.mpr ⟨l,r⟩).trans c)).le

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

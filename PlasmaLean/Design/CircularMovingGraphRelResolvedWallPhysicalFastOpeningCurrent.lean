/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOpeningDamping

/-! # Integrated current and Maxwell control with arbitrary neutron scattering -/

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
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

variable {K t : ℝ} {Z : Species.Phase → ℝ}
namespace Wave
open Onset

/-- Use the uniform ceiling on a short interval, then compare only
charged particles with the isotropic solution on the remainder. -/
theorem charged_current_small (h : Chamber d L hi) (f : Charged.Controlled d L hi) (p : 0 < η) :
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
    ∀ {K} (r : Physical d L hi α K),
    (∫ t in (0:ℝ)..10, ‖r.evolution.J t‖) ≤ η := by
  let C := currentBound b Λ L
  have w : 0 ≤ C := Real.sqrt_nonneg _
  let s := min 1 (η / (2*(C+1)))
  have i : s ∈ Ioo (0:ℝ) 10 :=
    ⟨by unfold s; positivity,(min_le_left ..).trans_lt (by norm_num)⟩
  have k : C*s ≤ η/2 := by
    have x : s*(2*(C+1)) ≤ η :=
      (le_div_iff₀ (by positivity : 0 < 2*(C+1))).mp (min_le_right ..)
    linarith only [i.1,x]
  have e : 0 < η/20 := by positivity
  obtain ⟨_,y⟩ := h.limit
  obtain ⟨H,q,m⟩ := charged_current_decay f y i e
  refine ⟨H,q,?_⟩
  intro α u l K r
  have n := r.evolution.whole.timeInt.norm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (b:=s) n.intervalIntegrable n.intervalIntegrable]
  have y := cap_integral (f:=r.evolution.J) i.1.le (ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc_right i.2.le) (current_cap r))
  have z := cap_integral (f:=r.evolution.J) i.2.le (m α u l r)
  rw [sub_zero] at y
  exact (add_le_add (y.trans k) z).trans (by nlinarith only [e,i.1])

/-- The Maxwell response to the plasma current is uniformly small
throughout the pulse, including the initial layer. -/
theorem charged_all_time (h : Chamber d L hi) (f : Charged.Controlled d L hi) (p : 0 < η) :
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
    ∀ {K} (r : Physical d L hi α K),
    ∀ t ∈ Icc (0:ℝ) 10,
    ‖forced (field v d.width d.length) (fun s => -r.evolution.J s) t -
      MaxwellGroup.free t (field v d.width d.length)‖ ≤ η := by
  obtain ⟨H,q,k⟩ := charged_current_small h f p
  refine ⟨H,q,?_⟩
  intro α u l K r t ht
  exact (duhamel r ht).trans (k α u l r)

end Wave
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

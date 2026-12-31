/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveCurrent

/-! # Uniform decay of the physical current after every positive delay -/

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

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


theorem current_decay (f : Controlled d L hi) (j : Isotropic d L hi Y)
    (p : s ∈ Ioo (0:ℝ) 10) (e : 0 < η) :
    ∀ᶠ α : Fin 6 → ℝ in atTop, ∀ {K} (r : Physical d L hi α K),
    ∀ᵐ t ∂volume.restrict (Ioc s (10:ℝ)), ‖-r.evolution.J t‖ ≤ η := by
  let q := Spatial.chargeUnit ε
  let C := Real.sqrt (flowCost (charges q) L)
  have a : 0 ≤ C := Real.sqrt_nonneg _
  let m := η/(C+1)
  have k : 0 < m := div_pos e (by positivity)
  filter_upwards [f.strong j p k] with α h K r
  have i : Ioc s (10:ℝ) ⊆ Ioc 0 10 := Ioc_subset_Ioc_left p.1.le
  filter_upwards [ae_restrict_of_ae_restrict_of_subset i (current_eq r),
    ae_restrict_mem measurableSet_Ioc] with t g w
  obtain ⟨F,z,y⟩ := h r t (Ioc_subset_Icc_self w)
  have n : MemLp F 2 Species.ν := by
    simpa only [sub_add_cancel] using z.mem.add (Lp.memLp (Y t))
  rw [norm_neg,g F n y,subtract _ _ n (Lp.memLp (Y t)),
    even_current _ _ j (Ioc_subset_Icc_self (i w)),zero_add]
  refine (current_cost _ _ z).trans ?_
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) k.le).trans
    (div_mul_cancel₀ η (by positivity : C+1 ≠ 0)).le

theorem current_decay_chamber (h : Chamber d L hi)
    (p : s ∈ Ioo (0:ℝ) 10) (e : 0 < η) :
    ∀ᶠ α : Fin 6 → ℝ in atTop, ∀ {K} (r : Physical d L hi α K),
    ∀ᵐ t ∂volume.restrict (Ioc s (10:ℝ)), ‖-r.evolution.J t‖ ≤ η := by
  obtain ⟨_,y⟩ := h.limit
  exact current_decay h.controlled y p e

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

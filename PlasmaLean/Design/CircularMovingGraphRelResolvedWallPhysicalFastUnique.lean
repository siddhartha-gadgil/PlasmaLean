/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompanion

/-! # Strong uniqueness for the phase-space reaction equation -/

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

theorem unique_path {A B U V : ℝ → RelJump.Square} {a : TrialSource b hi}
    (ca : ContinuousOn A (Icc (0:ℝ) 10)) (cb : ContinuousOn B (Icc (0:ℝ) 10))
    (eq : A 0 = B 0)
    (fa : ∀ s ∈ Ioo (0:ℝ) 10, HasDerivAt A (U s) s ∧ LocalRHS a L s (A s) (U s))
    (fb : ∀ s ∈ Ioo (0:ℝ) 10, HasDerivAt B (V s) s ∧ LocalRHS a L s (B s) (V s))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) : A t = B t := by
  obtain ⟨k,_,e⟩ := costAt b L hi
  let D := fun t => A t - B t
  have c : ContinuousOn D (Icc (0:ℝ) 10) := ca.sub cb
  obtain h|p := ht.1.eq_or_lt
  · exact h ▸ eq
  have u : ∀ᶠ s in 𝓝[>] (0:ℝ), ‖D t‖ ≤ ‖D s‖ * Real.exp (k*(t-s)) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)]
      with s hs lt
    have i : Ico s t ⊆ Ioo (0:ℝ) 10 := fun r hr => ⟨lt_of_lt_of_le hs hr.1,hr.2.trans_le ht.2⟩
    rw [← gronwallBound_ε0]
    refine norm_le_gronwallBound_of_norm_deriv_right_le (f':=fun r => U r - V r)
      (c.mono (Icc_subset_Icc (le_of_lt hs) ht.2))
      (fun r hr => ((fa r (i hr)).1.sub (fb r (i hr)).1).hasDerivWithinAt)
      le_rfl (fun r hr => ?_) t ⟨le_of_lt lt,le_rfl⟩
    rw [add_zero]
    exact LocalRHS.lipschitz e (fa _ (i hr)).2 (fb _ (i hr)).2
  have l : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 (D 0)) := by
    apply (c 0 (left_mem_Icc.mpr (by norm_num))).mono_of_mem_nhdsWithin
    exact mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 10 by norm_num))))
      (fun r v => ⟨le_of_lt v.1,le_of_lt v.2⟩)
  have z := le_of_tendsto_of_tendsto tendsto_const_nhds
    (l.norm.mul (show Continuous (fun s => Real.exp (k*(t-s))) by fun_prop).continuousWithinAt) u
  have init : D 0 = 0 := sub_eq_zero.mpr eq
  rw [init,norm_zero,zero_mul] at z
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm z (norm_nonneg _)))

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

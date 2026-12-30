/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFamily

/-! # Free Maxwell probes commute with smoothing the launch -/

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

variable {τ β c ε T M R P₀ K₀ w Λ N Q L F δ C₀ : ℝ}
    {v : Device τ β} {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {P : Parameters} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {e : ℝ} {k : MaxwellGroup.Kernel} {f₀ : Total} {u₀ : MaxwellGroup.State}

open MaxwellGroup.Kernel

def probe (k : MaxwellGroup.Kernel) (z : Space) : MaxwellGroup.State →L[ℝ] Fiber :=
  LinearMap.mkContinuous {
    toFun := fun u => k.observe u z
    map_add' := by
      intro a b
      unfold MaxwellGroup.Kernel.observe
      rw [← integral_add (k.observe_int a z) (k.observe_int b z)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add a b] with y e
      rw [e,Pi.add_apply,smul_add]
    map_smul' := by
      intro c a
      change k.observe (c • a) z = c • k.observe a z
      unfold MaxwellGroup.Kernel.observe
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul c a] with y e
      rw [e,Pi.smul_apply,smul_comm]
  } k.size (fun u => k.observe_bound u z)

theorem probe_blend (b k : MaxwellGroup.Kernel) (u : MaxwellGroup.State)
    (t : ℝ) (z : Space) :
    k.observe (free t (b.blend u)) z =
      ∫ x, b.f x • k.observe (free t u) (z-x) := by
  let A := (probe k z).comp ((free t).toContinuousLinearMap.restrictScalars ℝ)
  change A (∫ x, b.f x • moved x u) = _
  rw [← A.integral_comp_comm (b.blend_int u)]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul]
  change b.f x • k.observe (free t (moved x u)) z = _
  rw [← moved_free,moved_observe]

theorem probe_bound {B : ℝ} {b : MaxwellGroup.Kernel} (u : MaxwellGroup.State)
    (h : b.UnitAt w) (k : MaxwellGroup.Kernel) (t : ℝ) (z : Space)
    (A : Fiber →L[ℝ] Space) (bd : ∀ x, ‖A (k.observe (free t u) x)‖ ≤ B) :
    ‖A (k.observe (free t (b.blend u)) z)‖ ≤ B := by
  let F := A.comp ((probe k z).comp ((free t).toContinuousLinearMap.restrictScalars ℝ))
  change ‖F (∫ x, b.f x • moved x u)‖ ≤ _
  rw [← F.integral_comp_comm (b.blend_int u)]
  refine (norm_integral_le_of_norm_le ((CapLocal.kernel_int b).mul_const B) ?_).trans ?_
  · filter_upwards with x
    rw [map_smul,norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    change ‖A (k.observe (free t (moved x u)) z)‖ ≤ B
    rw [← moved_free,moved_observe]
    exact bd _
  rw [integral_mul_const,h.l1,one_mul]

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

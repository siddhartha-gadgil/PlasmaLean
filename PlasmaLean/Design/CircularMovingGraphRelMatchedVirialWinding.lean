/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialKernel

/-! # Exact cancellation of the magnetic cross term for volume coils -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground InnerProductSpace
open scoped Classical
open Mollifier Mollifier.Residual LaunchStress

namespace Virial

variable {τ β : ℝ} {v : Device τ β} {r M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}

/-- The winding field is orthogonal to the change of the self-field in
any admissible smoothing. The winding itself need not vanish in the gas. -/
theorem winding_cancel (u : Traces v) (p : 0 < r)
    (m : cthickening r (outsideRegion v) ⊆ v.W) :
    (∫ x, ⟪change v r x,v.H x⟫) = 0 := by
  obtain ⟨I,a,e,d,l,h⟩ := winding_sources m
  have swap := integral_integral_swap (pairing_int a l p h)
  have z (y : Space) : (∫ x, ⟪change v r x,currentKernel x y (I y)⟫) = 0 := by
    by_cases i : I y = 0
    · simp [i,currentKernel,cross,crossProduct]
    have j : y ∉ cthickening r (outsideRegion v) :=
      fun k => (not_le_of_gt l) (by simpa using h y k y i)
    simp_rw [real_inner_comm (currentKernel _ _ _)]
    exact kernel_orthogonal u p j (I y)
  have f (x : Space) :
      ⟪change v r x,v.H x⟫ = (pulsePermeability / (4*Real.pi)) *
        (∫ y, ⟪change v r x,currentKernel x y (I y)⟫) := by
    by_cases k : x ∈ cthickening r (outsideRegion v)
    · rw [e,volumeField,real_inner_smul_right,integral_inner (source_int a l (h x k))]
    simp [change_zero p k]
  simp_rw [f]
  rw [integral_const_mul,swap]
  simp_rw [z]
  simp

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

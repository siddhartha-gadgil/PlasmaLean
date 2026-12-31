/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialOrthogonal

/-! # The magnetic mixing contribution to the integrated launch pressure -/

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

/-- Exact virial identity using only the finite-energy self-field.
The pressure increment is independent of the particular balanced correction. -/
theorem corrected (p : 0 < r) (a : Correction J r M S)
    (sub : cthickening r (outsideRegion v) ⊆ v.W)
    (d : ∀ x ∈ v.W, ∀ e, fieldDiv (LaunchStress.corrected J r S e) x = 0) :
    (∫ x, pressure J r S x) = 32 * Stability.pulseVolume v.v +
      ((∫ x, ‖selfField v x‖^2) - (∫ x, ‖smoothField r (selfField v) x‖^2)) / 6 := by
  rw [total p a sub d,magnetic_difference u p sub]

open Kernel Resolved Resolved.WallPhysical

variable {c e w Λ : ℝ} {x : Zone v.a c 1}
    {b : Family J x e M 10} {W : Set Space} {D : ℝ → Ray.MatrixField}
    (d : Loaded b W D w Λ)

include d

/-- The exact pressure budget of any valid loaded launch, in reference coordinates. -/
theorem gain :
    (∫ y, pressure J (w/Λ) (D (w/Λ)) y) = 32 * Stability.pulseVolume v.v +
      ((∫ y, ‖selfField v y‖^2) - (∫ y, ‖smoothField (w/Λ) (selfField v) y‖^2)) / 6 :=
  corrected (div_pos d.width d.length) d.stress (clearance d) (balanced d)

/-- Smoothing can only increase the integrated scalar pressure. -/
theorem lower :
    32 * Stability.pulseVolume v.v ≤ ∫ y, pressure J (w/Λ) (D (w/Λ)) y := by
  rw [gain d]
  exact le_add_of_nonneg_right
    (div_nonneg (sub_nonneg.mpr (mixing v (div_pos d.width d.length)).2) (by norm_num))

/-- The pressure rise costs at most one third of the initial magnetic self-energy. -/
theorem upper :
    (∫ y, pressure J (w/Λ) (D (w/Λ)) y) ≤ 32 * Stability.pulseVolume v.v +
      (∫ y, ‖selfField v y‖^2)/6 := by
  rw [gain d]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (sub_le_self _ (integral_nonneg fun _ => sq_nonneg _)) (by norm_num))

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

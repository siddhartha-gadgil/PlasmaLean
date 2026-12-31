/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialPressure
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeLaunch

/-! # Integrated magnetic work for the prepared discharge -/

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

open Kernel Resolved Resolved.WallPhysical

variable {c e w Λ : ℝ} {x : Zone v.a c 1}
    {b : Family J x e M 10} {W : Set Space} {D : ℝ → Ray.MatrixField}
    (d : Loaded b W D w Λ)

include d

/-- The closed support of every virial test stays inside the vessel. -/
theorem clearance : cthickening (w/Λ) (outsideRegion v) ⊆ v.W := by
  have h := d.initial.contained
  rw [gas,expand_layer d.length,expand_closure d.length,
    closure_thickening (div_pos d.width d.length)] at h
  exact fun z m => (expand_mem d.length).mp (h ((expand_mem d.length).mpr m))

/-- Return the actual stress balance to the reference coordinates. -/
theorem balanced (y : Space) (hy : y ∈ v.W) (z : Space) :
    fieldDiv (LaunchStress.corrected J (w/Λ) (D (w/Λ)) z) y = 0 := by
  have g := d.initial.balanced (Λ • y) ((expand_mem d.length).mpr (subset_closure hy)) z
  have a (F : Space → Space) :
      fieldDiv (fun y => F (Λ⁻¹ • y)) (Λ • y) = Λ⁻¹ * fieldDiv F y := by
    rw [fieldDiv,fderiv_comp_smul,inv_smul_smul₀ d.length.ne']
    simp [fieldDiv,divOp,Finset.mul_sum]
  rw [physical_row d.profile.data d.width d.length d.stress,a] at g
  exact (mul_eq_zero.mp g).resolve_left (inv_ne_zero d.length.ne')

/-- Every loaded state satisfies the exact pressure identity independently
of the pulse dynamics and angular coefficients. -/
theorem loaded :
    (∫ y, pressure J (w/Λ) (D (w/Λ)) y) = 32 * Stability.pulseVolume v.v +
      ((∫ y, ‖v.v.field v.H y‖^2) - (∫ y, ‖Residual.field v (w/Λ) y‖^2)) / 6 :=
  total (div_pos d.width d.length) d.stress (clearance d) (balanced d)

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

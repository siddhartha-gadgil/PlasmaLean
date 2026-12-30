/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedEnergy

/-! # A single enclosure for the smooth gas and the moving Maxwell perturbation -/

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

open LaunchCap Pulse RelJump
open Rel.Kernel.Local.Reaction
variable {τ β c e T P₀ R N Q L F S C₀ : ℝ} {P : Parameters}
    {v : Device τ β} {p : 0 ≤ T} {s : Sensors} {d : 0 ≤ P.A+T*N}
    {hi : Rel.Collision.A+7000 ≤ F} {rate : Fin 6 → ℝ → ℝ}
    {h : ∀ i, Measurable (rate i)} {δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
variable {Λ w : ℝ} {pw : 0 < w} {pΛ : 0 < Λ} {f₀ : Total}

open Mollifier
def enclosure (v : Device τ β) (w Λ : ℝ) :=
  cthickening w (Dilation.back Λ ⁻¹' closure (outsideRegion v))

theorem compact_enclosure (v : Device τ β) (w : ℝ) (pΛ : 0 < Λ) :
    IsCompact (enclosure v w Λ) := by
  let e := (Homeomorph.smulOfNeZero Λ pΛ.ne' : Space ≃ₜ Space)
  have z : Dilation.back Λ ⁻¹' closure (outsideRegion v) = e '' closure (outsideRegion v) := by
    rw [e.image_eq_preimage_symm]
    rfl
  rw [enclosure,z]
  exact (v.v.dom.co.image e.continuous).cthickening

theorem tube_subset {A : Set Space} (i : A ⊆ closure (outsideRegion v)) :
    thickening w (expand Λ A) ⊆ enclosure v w Λ := by
  intro x h
  obtain ⟨y,j,a⟩ := mem_thickening_iff.mp h
  exact mem_cthickening_of_dist_le _ y _ _ (i j) a.le

theorem gas_subset : gas v w Λ ⊆ enclosure v w Λ :=
  tube_subset subset_closure

theorem faces_subset : thickening w (expand Λ (faces v)) ⊆ enclosure v w Λ :=
  tube_subset (union_subset (frontier_subset_closure.trans (closure_mono v.v.dom.nested))
    frontier_subset_closure)

theorem clearance (v : Device τ β) (pw : 0 < w) (ps : 0 ≤ S) :
    ∀ᶠ Λ : ℝ in atTop, cthickening S (enclosure v w Λ) ⊆ Dilation.back Λ ⁻¹' v.K := by
  filter_upwards [coil_clearance v.v (S+w)] with Λ h
  exact (cthickening_cthickening_subset ps pw.le _).trans h

theorem profile_vacant {x : Zone v.a c 1} {u : Traces v} {J : Gaps u}
    {Rₘ C K D : ℝ} {Z : Space → Space →ₗ[ℝ] Space}
    (a : Profile J x e w Λ Rₘ C K D Z) :
    ∀ᵐ y ∂ν, y.1 ∉ enclosure v w Λ → a.data.total y = 0 := by
  filter_upwards [a.data.law] with y h ne
  rw [h]
  exact by_contra fun m => ne (gas_subset (a.data.support y m).1)

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

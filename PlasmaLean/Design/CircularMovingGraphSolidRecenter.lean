/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSolidFilled

/-! # Recentring a disk without changing any boundary labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace Solid

variable {R z S w : ℝ → ℝ → ℝ} {a t u : ℝ} {x y : ℂ}

open TauCeti

/-- Move the centre to a prescribed interior point by interpolation along each
ray. The Lipschitz seminorm of the change equals the size of the displacement. -/
theorem recenter_estimate (y : ℂ) :
    ApproximatesLinearOn (fun x : ℂ => x + (1 - ‖x‖) • y)
      (ContinuousLinearMap.id ℝ ℂ) univ ‖y‖₊ := by
  intro a _ b _
  rw [ContinuousLinearMap.id_apply,show a + (1 - ‖a‖) • y -
    (b + (1 - ‖b‖) • y) - (a-b) = (1 - ‖a‖) • y - (1 - ‖b‖) • y by abel]
  rw [← sub_smul,sub_sub_sub_cancel_left,norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le b a).trans_eq (norm_sub_rev b a))
    (norm_nonneg y)

/-- Global homeomorphism realizing the change of centre. -/
def recenter (h : ‖y‖ < 1) : ℂ ≃ₜ ℂ :=
  (recenter_estimate y).toHomeomorph _ (f' := ContinuousLinearEquiv.refl ℝ ℂ) (.inr (by
    change ‖y‖₊ < ‖ContinuousLinearMap.id ℝ ℂ‖₊⁻¹
    rw [ContinuousLinearMap.nnNorm_id,inv_one]
    exact h))

/-- The boundary stays fixed. -/
theorem recenter_fixed (h : ‖y‖ < 1) (x : ℂ) (hx : ‖x‖ = 1) : recenter h x = x := by
  change x + (1 - ‖x‖) • y = x
  rw [hx,sub_self,zero_smul,add_zero]

/-- Restriction to the closed disk. -/
def recenter_disk (h : ‖y‖ < 1) : Disk ≃ₜ Disk :=
  ((recenter h).image Disk).trans (Homeomorph.setCongr (disk_fixed (recenter h)
    fun u => recenter_fixed h u (Circle.norm_coe _)))

/-- Formula for the restricted change of centre. -/
theorem recenter_disk_apply (h : ‖y‖ < 1) (x : Disk) :
    (recenter_disk h x : ℂ) = (x : ℂ) + (1 - ‖(x:ℂ)‖) • y := rfl

/-- The change of centre may be performed simultaneously in every azimuth. -/
def recenter_all {f : Circle → ℂ} (h : ∀ u, ‖f u‖ < 1) (p : SolidTorus) : SolidTorus :=
  (recenter_disk (h p.2) p.1,p.2)

/-- Continuity, including across the seam. -/
theorem recenter_cont {f : Circle → ℂ} (h : ∀ u, ‖f u‖ < 1) (c : Continuous f) :
    Continuous (recenter_all h) := by
  have g : Continuous (fun p : SolidTorus => (recenter_disk (h p.2) p.1 : ℂ)) := by
    simp only [recenter_disk_apply]
    fun_prop
  exact (g.subtype_mk (fun p => (recenter_disk (h p.2) p.1).property)).prodMk continuous_snd

/-- The angular coordinates are unchanged on the whole parameter boundary. -/
theorem recenter_rim {f : Circle → ℂ} (h : ∀ u, ‖f u‖ < 1) {p : SolidTorus}
    (hp : p ∈ range SolidTorus.boundaryInclusion) : recenter_all h p = p := by
  rw [SolidTorus.range_boundaryInclusion] at hp
  exact Prod.ext (Subtype.ext (recenter_fixed (h p.2) p.1 hp)) rfl

/-- Bijectivity is checked in each individual disk. -/
theorem recenter_bij {f : Circle → ℂ} (h : ∀ u, ‖f u‖ < 1) :
    Function.Bijective (recenter_all h) := by
  constructor
  · rintro ⟨x,u⟩ ⟨y,v⟩ eq
    obtain rfl := show u = v from congrArg Prod.snd eq
    exact Prod.ext ((recenter_disk (h u)).injective (congrArg Prod.fst eq)) rfl
  rintro ⟨x,u⟩
  exact ⟨((recenter_disk (h u)).symm x,u),Prod.ext ((recenter_disk _).apply_symm_apply _) rfl⟩

/-- No interior material is gained or lost under recentering. -/
theorem recenter_inside {f : Circle → ℂ} (h : ∀ u, ‖f u‖ < 1) :
    recenter_all h '' inside = inside := by
  have b : inside = (range SolidTorus.boundaryInclusion)ᶜ := by
    ext p
    refine ⟨fun hp hb => ?_,fun hp => (split p).resolve_right hp⟩
    rw [SolidTorus.range_boundaryInclusion] at hb
    exact (show ‖(p.1 : ℂ)‖ < 1 from hp).ne hb
  have g : EqOn (recenter_all h) id (range SolidTorus.boundaryInclusion) :=
    fun _ hp => recenter_rim h hp
  rw [b,image_compl_eq (recenter_bij h),g.image_eq,image_id]

end Solid
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

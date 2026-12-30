/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationDiffeomorphism

/-! # A global C² signed distance function near the compact interface -/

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
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

namespace Geometry
open Audit.Custom

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {W P : Set Space}
    {b : Audit.Custom.Normal Ψ i} {g f : Label} {r s d : ℝ} {p q : Plane} {x : Space}

namespace Travel
variable {V : Space → Space} {Φ : Space ≃ₜ Space} {A : Space → ℝ} {K L t : ℝ}

structure Gauge (b : Audit.Custom.Normal Ψ i) (A : Space → ℝ) (L d : ℝ) : Prop where
  reg : RegularMove Ψ
  c : ContDiff ℝ 2 A
  lip : ∀ x y : Space, |A x - A y| ≤ L*‖x-y‖
  slope : ∀ x y : Space, ‖fderiv ℝ A x - fderiv ℝ A y‖ ≤ L*‖x-y‖
  one : 1 ≤ L
  small : 0 < d
  inside : d < b.width
  radius : L * (2*d) ≤ 1/8
  agree : ∀ p x, ‖x - movedPoint Ψ i p‖ ≤ 2*d → x ∈ strip b ∧ A =ᶠ[𝓝 x] distOut b

private theorem compact_lip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (c : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    ∃ L : ℝ, ∀ x y, ‖f x - f y‖ ≤ L*‖x-y‖ := by
  obtain ⟨u,v⟩ := (k.fderiv ℝ).exists_bound_of_continuous (c.continuous_fderiv one_ne_zero)
  exact ⟨u,fun x y => (convex_univ : Convex ℝ (univ : Set Space)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => c.differentiable one_ne_zero z) (fun z _ => v z)
    (mem_univ y) (mem_univ x)⟩

private theorem lip_pair (c : ContDiff ℝ 2 A) (k : HasCompactSupport A) :
    ∃ L : ℝ, 1 ≤ L ∧ (∀ x y, |A x - A y| ≤ L * ‖x-y‖) ∧
      ∀ x y, ‖fderiv ℝ A x - fderiv ℝ A y‖ ≤ L * ‖x-y‖ := by
  obtain ⟨u,v⟩ := compact_lip (c.of_le (by norm_num)) k
  obtain ⟨m,j⟩ := compact_lip (c.fderiv_right (by norm_num)) (k.fderiv ℝ)
  refine ⟨max 1 (max u m),le_max_left _ _,?_,?_⟩
  · intro x y
    rw [← Real.norm_eq_abs]
    exact (v x y).trans (mul_le_mul_of_nonneg_right
      ((le_max_left u m).trans (le_max_right 1 _)) (norm_nonneg _))
  exact fun x y => (j x y).trans (mul_le_mul_of_nonneg_right
    ((le_max_right u m).trans (le_max_right 1 _)) (norm_nonneg _))

private theorem distance (b : Audit.Custom.Normal Ψ i) :
    ∃ A : Space → ℝ, ContDiff ℝ 2 A ∧ HasCompactSupport A ∧ ∃ r > (0:ℝ),
    cthickening r (range (movedPoint Ψ i)) ⊆ strip b ∩ interior {x | A x = distOut b x} := by
  have cp := compact_surface Ψ i
  have sub : range (movedPoint Ψ i) ⊆ strip b := by
    rintro _ ⟨p,rfl⟩
    exact strip_mem b p
  obtain ⟨A,c,k,z⟩ := cut_regular cp (strip_open b) sub (le_refl (2:ℕ∞ω))
    (show ContDiffOn ℝ 2 (distOut b) (strip b) from
      fun x hx => (coordinate x hx).contDiffWithinAt)
  have x : range (movedPoint Ψ i) ⊆ interior {x | A x = distOut b x} :=
    fun y hy => mem_interior_iff_mem_nhds.mpr (z y hy)
  obtain ⟨r,pr,w⟩ := cp.exists_cthickening_subset_open
    ((strip_open b).inter isOpen_interior) (subset_inter sub x)
  exact ⟨A,c,k,r,pr,w⟩

theorem gauge (b : Audit.Custom.Normal Ψ i) (h : RegularMove Ψ) :
    ∃ A L d, Gauge b A L d := by
  obtain ⟨A,c,k,r,pr,w⟩ := distance b
  obtain ⟨L,l,f,g⟩ := lip_pair c k
  have z₀ : 0 < L := zero_lt_one.trans_le l
  let d := min (b.width/2) (min (r/2) ((1/16)/L))
  have s := (min_le_right (b.width/2) (min (r/2) ((1/16)/L))).trans (min_le_right _ _)
  refine ⟨A,L,d,h,c,f,g,l,lt_min (half_pos b.pos) (by positivity),
    (min_le_left _ _).trans_lt (half_lt_self b.pos),?_,?_⟩
  · have o : d*L ≤ 1/16 := (le_div_iff₀ z₀).mp s
    linarith only [o]
  intro p y e
  have a : d ≤ r/2 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨b',h'⟩ := w (mem_cthickening_of_dist_le y (movedPoint Ψ i p) r _
    (mem_range_self p) (by rw [dist_eq_norm]; linarith only [a,e]))
  exact ⟨b',mem_interior_iff_mem_nhds.mp h'⟩

end Travel

end Geometry

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

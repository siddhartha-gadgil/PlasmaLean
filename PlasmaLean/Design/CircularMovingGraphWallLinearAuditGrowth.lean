/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditAverages

/-! # Fixed spatial bounds for the background and the inward shift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

namespace Mollify

variable {D : Set Space} {d : Space → ℝ} {B V : Space → Space} {t : ℝ}
  {X R : ShellL2 D} {w : L2box D ℝ}

open Metric
variable {G : Space → ℝ} {L : ℝ}
variable {M C : ℝ} {x y : Space}

structure Growth (D : Set Space) (V B : Space → Space) (M : ℝ) : Prop where
  pos : 0 ≤ M
  shift : ∀ y ∈ D, ‖V y‖ ≤ M
  dshift : ∀ y ∈ D, ‖fderiv ℝ V y‖ ≤ M
  field : ∀ y ∈ D, ‖B y‖ ≤ M
  smooth : ∀ y ∈ D, DifferentiableAt ℝ B y
  dfield : ∀ y ∈ D, ‖fderiv ℝ B y‖ ≤ M
  lip : ∀ x ∈ D, ∀ y ∈ D, ‖B x - B y‖ ≤ M * ‖x - y‖

theorem field_lip (s : WallPath.Side D B) :
    ∃ M : ℝ, ∀ x ∈ D, ∀ y ∈ D, ‖B x - B y‖ ≤ M * ‖x - y‖ := by
  obtain ⟨Ω,op,sub,h⟩ := s.ext
  obtain ⟨F,r,k,e⟩ := cut_regular s.cp op sub (by norm_num) h
  obtain ⟨M,b⟩ := (r.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (k.fderiv ℝ)
  refine ⟨M,?_⟩
  intro x hx y hy
  rw [← (e x (subset_closure hx)).eq_of_nhds,← (e y (subset_closure hy)).eq_of_nhds]
  exact (convex_univ : Convex ℝ (univ : Set Space)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => r.differentiable one_ne_zero z) (fun z _ => b z) (mem_univ _) (mem_univ _)

theorem growth (s : WallPath.Side D B) (r : ContDiff ℝ 1 V) :
    ∃ M, Growth D V B M := by
  obtain ⟨J,_,j⟩ := background_bound s
  obtain ⟨K,k⟩ := s.cp.exists_bound_of_continuousOn r.continuous.continuousOn
  obtain ⟨H,h⟩ := s.cp.exists_bound_of_continuousOn
    (r.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨L,l⟩ := field_lip s
  refine ⟨max 0 (max (max J K) (max H L)),le_max_left _ _,?_,?_,?_,
    fun y hy => (j y hy).1,?_,?_⟩
  · exact fun y hy => (k y (subset_closure hy)).trans (by grind)
  · exact fun y hy => (h y (subset_closure hy)).trans (by grind)
  · exact fun y hy => (j y hy).2.1.trans (by grind)
  · exact fun y hy => (j y hy).2.2.trans (by grind)
  exact fun x hx y hy => (l x hx y hy).trans (mul_le_mul_of_nonneg_right
    (by grind) (norm_nonneg _))

theorem Growth.radius (b : Growth D V B M) (p : 0 < t) (hy : y ∈ D)
    (m : ‖x - point V t y‖ ≤ t) : ‖x - y‖ ≤ (1+M)*t := by
  have u : ‖point V t y - y‖ ≤ t * M := by
    rw [point,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos p]
    exact mul_le_mul_of_nonneg_left (b.shift y hy) p.le
  have w := dist_triangle x (point V t y) y
  simp only [dist_eq_norm] at w
  exact w.trans ((add_le_add m u).trans_eq (by ring))

theorem Growth.speed (b : Growth D V B M) (p : 0 < t) (hx : x ∈ D) (hy : y ∈ D)
    (m : ‖x - point V t y‖ ≤ t) :
    ‖B x - (B y + t • fderiv ℝ V y (B y))‖ ≤ t * (M * (1 + M) + M * M) := by
  rw [← sub_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos p]
  have f := (b.lip x hx y hy).trans (mul_le_mul_of_nonneg_left (b.radius p hy m) b.pos)
  have g := (ContinuousLinearMap.le_opNorm (fderiv ℝ V y) (B y)).trans
    (mul_le_mul (b.dshift y hy) (b.field y hy) (norm_nonneg _) b.pos)
  exact (add_le_add f (mul_le_mul_of_nonneg_left g p.le)).trans_eq (by ring)

end Mollify

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

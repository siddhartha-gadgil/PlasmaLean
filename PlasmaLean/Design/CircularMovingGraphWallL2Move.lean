/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Compose

/-! # C² neighbourhood of the identity at a fixed vessel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {X Y Z : Space → Space}
    {K U V D W : Set Space} {l μ p q δ H : ℝ} {f g : Label} {E : ℝ}
variable {ε : ℝ}

/-- The chart is fixed outside the vessel. On a compactly supported
perturbation the two derivative estimates suffice. -/
structure Move (Ψ : Space ≃ₜ Space) (W : Set Space) (ε : ℝ) : Prop where
  smooth : ContDiff ℝ 2 Ψ
  fixed : ∀ x, x ∉ W → Ψ x = x
  close : ∀ x, ‖fderiv ℝ Ψ x - ContinuousLinearMap.id ℝ Space‖ < ε
  second : ∀ x, ‖fderiv ℝ (fderiv ℝ Ψ) x‖ < ε

theorem Move.image (m : Move Ψ W ε) : Ψ '' W = W := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    by_contra no
    have e := Ψ.injective (m.fixed _ no)
    exact no (e.symm ▸ hy)
  intro hx
  obtain ⟨y,rfl⟩ := Ψ.surjective x
  exact ⟨y,by
    by_contra h
    rw [m.fixed _ h] at hx
    exact h hx,rfl⟩

theorem distortion :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ Ψ : Space ≃ₜ Space, ∀ W : Set Space, Move Ψ W ε →
      (∀ x, (fderiv ℝ Ψ x).IsInvertible) ∧
      (∀ x, |(fderiv ℝ Ψ x).det| * ‖(fderiv ℝ Ψ x).inverse‖^2 ≤ 2) := by
  let I := ContinuousLinearMap.id ℝ Space
  have inv : I.IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ Space,rfl⟩
  have di : I.det = 1 := LinearMap.det_id
  have con : ContinuousAt (fun A : Space →L[ℝ] Space => |A.det| * ‖A.inverse‖^2) I :=
    ContinuousLinearMap.continuous_det.continuousAt.abs.mul
      ((inv.contDiffAt_map_inverse (n := 1)).continuousAt.norm.pow 2)
  have hi : |I.det| * ‖I.inverse‖^2 < 2 := by rw [di]; norm_num [I]
  have iv : ∀ᶠ A in 𝓝 I, A.IsInvertible :=
    ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds inv
  obtain ⟨a,pa,bd⟩ := _root_.Metric.eventually_nhds_iff.mp
    (iv.and (con.eventually (gt_mem_nhds hi)))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pa)] with ε he Φ V h
  have d (x : Space) := bd (y := fderiv ℝ Φ x)
    (by rw [dist_eq_norm]; exact (h.close x).trans he)
  exact ⟨fun x => (d x).1,fun x => (d x).2.le⟩

def strain (i : CurvedFace) (Ψ : Space ≃ₜ Space) (z : Plane) :=
  fderiv ℝ Ψ (i.toTestFace.map z) - ContinuousLinearMap.id ℝ Space

theorem change_smooth (i : CurvedFace) (c : ContDiff ℝ 2 Ψ) :
    ContDiff ℝ 1 (strain i Ψ) :=
  ((c.fderiv_right (m := 1) (by norm_num)).comp i.ak.contDiff).sub contDiff_const

theorem change_small (i : CurvedFace) (pδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ Ψ : Space ≃ₜ Space, ∀ W : Set Space, Move Ψ W ε →
      Small δ (strain i Ψ) := by
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  have ci : ContDiff ℝ 1 i.toTestFace.map := i.ak.contDiff
  obtain ⟨M,b⟩ := cp.exists_bound_of_continuousOn
    (ci.continuous_fderiv one_ne_zero).continuousOn
  have p : 0 < |M|+1 := by positivity
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pδ),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos pδ p))] with ε he hε Φ A m q hq
  refine ⟨(m.close _).trans he,?_⟩
  have cd := m.smooth.fderiv_right (m := 1) (by norm_num)
  have e := (((cd.differentiable one_ne_zero _).hasFDerivAt.comp q
    (ci.differentiable one_ne_zero q).hasFDerivAt).sub_const
    (ContinuousLinearMap.id ℝ Space)).fderiv
  unfold strain
  erw [e]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_comp_le _ _) ?_
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left ((b _ hq).trans (by linarith [le_abs_self M])) (norm_nonneg _))
    ((lt_div_iff₀ p).mp ((m.second _).trans hε))

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow

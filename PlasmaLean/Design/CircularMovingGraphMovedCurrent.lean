/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMovedMatch

/-! # Full transported currents as Green data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Fields.QSRank

variable (Ψ : Space ≃ₜ Space) (i : CurvedFace)

variable {Ψ} {K : Set Space} (h : RegularMove Ψ)


variable {B : Space → Space}

def movedCurrent (Ψ : Space ≃ₜ Space) (B : Space → Space) (J : BoundaryCurrent 9 i) (q : Plane) :=
  fderiv ℝ Ψ (i.toTestFace.map q)
    (i.area q • cross (B (i.toTestFace.map q)) (i.N q) + J.J q)

theorem movedCurrent_descends (J : BoundaryCurrent 9 i) (p q : Plane)
    (e : i.toTestFace.map p = i.toTestFace.map q) :
    movedCurrent i Ψ B J p = movedCurrent i Ψ B J q := by
  simp only [movedCurrent,e,normal_descends i p q e,J.descends p q e,
    i.descends i.area_periodic.first i.area_periodic.second p q e]

theorem RegularOnSupport.on_face {C L : Set Space} (b : RegularOnSupport C L B)
    (sub : range i.toTestFace.map ⊆ C ∩ L) : ContDiff ℝ 9 (B ∘ i.toTestFace.map) := by
  obtain ⟨Ω,op,s,c⟩ := b
  exact contDiff_iff_contDiffAt.mpr fun q =>
    ((c.of_le (by norm_num : (9 : WithTop ℕ∞) ≤ 14)).contDiffAt
      (op.mem_nhds (s (sub (mem_range_self q))))).comp q i.ak.contDiff.contDiffAt

include h

theorem RegularMove.current_smooth (J : BoundaryCurrent 9 i)
    (cb : ContDiff ℝ 9 (B ∘ i.toTestFace.map)) :
    ContDiff ℝ 9 (movedCurrent i Ψ B J) := by
  have cj : ContDiff ℝ 9 (fderiv ℝ Ψ) := h.smooth.fderiv_right (by norm_num)
  exact (cj.comp i.ak.contDiff).clm_apply ((i.area_smooth.smul
    ((crossBilinear.contDiff.comp cb).clm_apply i.normal_analytic.contDiff)).add
      (by simpa using J.smooth : ContDiff ℝ 9 J.J))

theorem RegularMove.current_pair (J : BoundaryCurrent 9 i)
    (cb : ContDiff ℝ 9 (B ∘ i.toTestFace.map))
    {A : Space → Space} (ca : ContDiff ℝ 1 A) :
    fullPair J B (covector Ψ A) =
      ∫ q, ⟪A (movedPoint Ψ i q),movedCurrent i Ψ B J q⟫ ∂cellMeasure := by
  have cv := (covector_smooth (n := 1) (h.smooth.of_le (by norm_num)) ca).continuous
  have cp := cv.comp i.ak.continuous
  have m : Integrable (flux i (fun y => cross (covector Ψ A y) (B y))) cellMeasure :=
    cell_integrable ((jac_cont i.toClockFace).mul
      (((crossBilinear.continuous.comp cp).clm_apply cb.continuous).inner i.cn))
  have n : Integrable (fun q => ⟪covector Ψ A (i.toTestFace.map q),J.J q⟫) cellMeasure :=
    cell_integrable (cp.inner J.smooth.continuous)
  unfold fullPair faceCurl BoundaryCurrent.pair
  rw [← integral_add m n]
  apply integral_congr_ae
  filter_upwards with q
  have cyc (u v w : Space) : ⟪cross u v,w⟫ = ⟪u,cross v w⟫ := by
    simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  simp only [SmoothBoundary.flux,cyc,covector,ContinuousLinearMap.adjoint_inner_left,
    movedCurrent,movedPoint,map_add,map_smul,inner_add_right,real_inner_smul_right]

theorem RegularMove.current_match (oi : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (ci : IsCompact (closure (core i.R i.z)))
    (J : BoundaryCurrent 9 i) (cb : ContDiff ℝ 9 (B ∘ i.toTestFace.map)) (e : Space)
    (ck : IsClosed K) (off : Disjoint K (range (movedPoint Ψ i))) :
    ∃ b : Space → ℝ, ContDiff ℝ 4 b ∧ HasCompactSupport b ∧ Disjoint K (tsupport b) ∧
      MovedMatch Ψ i b (fun φ => fullPair J B (covector Ψ (rotAlong e φ))) := by
  let W := fun q => cross (movedCurrent i Ψ B J q) e
  have cw : ContDiff ℝ 9 W :=
    (crossBilinear.contDiff.comp (h.current_smooth i J cb)).clm_apply contDiff_const
  obtain ⟨b,c,k,d,m⟩ := h.match_load i oi axis ci cw
    (fun p q f => by simp only [W,movedCurrent_descends i J p q f]) ck off
  refine ⟨b,c,k,d,m.flat,fun φ a => ?_⟩
  have cz : ContDiff ℝ 1 (rotAlong e φ) := (crossBilinear e).contDiff.comp (gradient_test a).1
  rw [h.current_pair i J cb cz,← m.pair φ a,movedLoad]
  apply integral_congr_ae
  filter_upwards with q
  have cyc (u w : Space) : ⟪cross e u,w⟫ = ⟪u,cross w e⟫ := by
    simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  exact cyc _ _

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

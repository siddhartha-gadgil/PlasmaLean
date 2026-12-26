/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMovedTrace

/-! # Cancellation of moved surface loads -/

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


structure MovedMatch (Ψ : Space ≃ₜ Space) (i : CurvedFace) (b : Space → ℝ)
    (load : (Space → ℝ) → ℝ) : Prop where
  flat : ∀ x ∈ range (movedPoint Ψ i), fieldDiv (gradient b) x = 0 ∧
    fderiv ℝ (fieldDiv (gradient b)) x = 0 ∧
    fderiv ℝ (fderiv ℝ (fieldDiv (gradient b))) x = 0
  pair : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → load φ = movedGreen Ψ i b φ

include h in
theorem RegularMove.match_load (oi : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) {W : Plane → Space} (cw : ContDiff ℝ 9 W)
    (pw : ∀ p q, i.toTestFace.map p = i.toTestFace.map q → W p = W q)
    (ck : IsClosed K) (off : Disjoint K (range (movedPoint Ψ i))) :
    ∃ b : Space → ℝ, ContDiff ℝ 4 b ∧ HasCompactSupport b ∧ Disjoint K (tsupport b) ∧
      MovedMatch Ψ i b (movedLoad Ψ i W) := by
  let T := fun q => (movedArea Ψ i q)⁻¹ • W q
  have ct : ContDiff ℝ 9 T :=
    ((h.area_smooth i).inv fun q => (h.area_pos i q).ne').smul cw
  have desc (p q) (e : i.toTestFace.map p = i.toTestFace.map q) : T p = T q := by
    simp only [T,movedArea_descends Ψ i p q e,pw p q e]
  have np := movedNormal_descends Ψ i
  have cr : ContDiff ℝ (9 : ℕ) (fun q => cross (T q) (movedNormal Ψ i q)) := by
    norm_num
    exact (crossBilinear.contDiff.comp ct).clm_apply (h.normal_smooth i)
  obtain ⟨R,cR,_,_,r⟩ := h.trace i (by norm_num) cr
    (fun p q e => congrArg₂ cross (desc p q e) (np p q e)) ck off
  have c9 : ContDiff ℝ 9 R := by simpa using cR
  have dc : ContDiff ℝ 8 (fieldCurl R) := by
    have u : fieldCurl R = curlCLM ∘ fderiv ℝ R := by
      funext x
      rw [fieldCurl,Forms.curlOp_eq_curl]
      rfl
    rw [u]
    exact curlCLM.contDiff.comp (c9.fderiv_right (by norm_num))
  have cf : ContDiff ℝ 9 (fun q => ⟪T q,movedNormal Ψ i q⟫) :=
    ct.inner ℝ (h.normal_smooth i)
  have cg : ContDiff ℝ 8 (fun q => -⟪fieldCurl R (movedPoint Ψ i q),movedNormal Ψ i q⟫) :=
    ((dc.comp ((h.point_smooth i).of_le (by norm_num))).inner ℝ ((h.normal_smooth i).of_le (by norm_num))).neg
  obtain ⟨b,cb,kb,dis,t⟩ := h.harmonic_trace_two i cf cg
    (fun p q h => by rw [desc p q h,np p q h]) (fun p q h => by simp only [np p q h,movedPoint,h]) ck off
  refine ⟨b,cb.of_le (by norm_num),kb,dis,?_,?_⟩
  · rintro _ ⟨q,rfl⟩
    exact (t q).2.2
  · intro φ c
    exact h.surface_green i oi axis ci (c9.of_le (by norm_num)) (cb.of_le (by norm_num))
      c r (fun q => (t q).1) (fun q => (t q).2.1)

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

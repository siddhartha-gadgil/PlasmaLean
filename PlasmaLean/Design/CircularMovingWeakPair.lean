/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingEnergyCurl

/-! # Dipole reciprocity in the completed gradient space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
open Set Filter Topology Fields MeasureTheory Vacuum Axis Fields.QSRank
open CoilControl SmoothBoundary PhaseData
open scoped RealInnerProductSpace


theorem weak_pair (i : CurvedFace) (out : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (cp : IsCompact (closure (core i.R i.z)))
    (a : HarmonicSide (core i.R i.z)ᶜ) (ma : MemLp a.Y 2 (volume.restrict (core i.R i.z)ᶜ))
    (μ : ℝ) {y : Space} (hy : y ∉ closure (core i.R i.z)) (u v : Space) :
    let D := (core i.R i.z)ᶜ
    ∃ b : ShellL2 D, b ∈ gradientSpace D ∧
      (∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        (∫ x in D, ⟪b x,gradient φ x⟫) =
          -SmoothBoundary.cell (flux i (dipole μ y u v) * (φ ∘ i.toTestFace.map))) ∧
      ⟪b,ma.toLp a.Y⟫ =
        -SmoothBoundary.cell ((a.u ∘ i.toTestFace.map) * flux i (dipole μ y u v)) := by
  intro D
  obtain ⟨A,ca,k,eq⟩ := dipole_curl_lift cp μ hy u v
  have cover : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
    rw [i.closure_core_eq out]
    exact subset_union_right
  have matchF : flux i (fieldCurl A) = flux i (dipole μ y u v) := by
    funext q
    unfold flux
    rw [eq (cover (mem_range_self q))]
  have m := (curl_L2 ca k D).neg
  let b := neumannProjection D (m.toLp _)
  obtain ⟨mb,eb⟩ := (neumannProjection_iff m b).mp rfl
  refine ⟨b,mb,fun φ c h => (eb φ c h).trans ?_,?_⟩
  · simp only [Pi.neg_apply,inner_neg_left,integral_neg,D,i.curl_flux_pair out axis cp ca c h,matchF]
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have h : ⟪m.toLp _ - b,ma.toLp a.Y⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (energy_gradient op.measurableSet.compl a ma)
      (Submodule.sub_starProjection_mem_orthogonal (K := gradientSpace D) _)
  rw [inner_sub_left,sub_eq_zero] at h
  rw [← h,shell_inner, mul_comm (a.u ∘ i.toTestFace.map),← matchF,← i.energy_curl out axis cp ca k a,
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards [m.coeFn_toLp] with x hx
  simp only [hx,Pi.neg_apply,inner_neg_left]

end PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace

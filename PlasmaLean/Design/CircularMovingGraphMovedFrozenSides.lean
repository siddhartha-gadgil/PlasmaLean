/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMovedFrozen
public import PlasmaLean.Design.CircularMovingGraphMovedJumpTest
public import PlasmaLean.Design.CircularMovingGraphLocalBalance

/-! # The frozen-in magnetic load on a moved core and shell -/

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

variable {Ψ : Space ≃ₜ Space} {V B : Space → Space} {g h : Label}

private theorem frozen_mem (cv : ContDiff ℝ 1 V) (cb : ContDiff ℝ 1 B)
    {D K : Set Space} (cp : IsCompact K) (sub : D ⊆ K) :
    MemLp (frozen V B) 2 (volume.restrict D) := by
  have c : Continuous (frozen V B) := by
    have ca : ContDiff ℝ 1 (fun y => cross (V y) (B y)) :=
      (crossBilinear.contDiff.comp cv).clm_apply cb
    have da := ca.continuous_fderiv one_ne_zero
    unfold frozen fieldCurl curlOp
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).mpr
  exact ((c.norm.pow 2).continuousOn.integrableOn_compact cp).mono_set sub

/-- Every globally C¹ ambient displacement realizes the physical core side with
its normal projection. The frozen field is integrated over the moved domain. -/
theorem RegularMove.frozen_core (r : RegularMove Ψ) (i : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (cv : ContDiff ℝ 1 V) (cb : ContDiff ℝ 1 B)
    (tan : ∀ q, ⟪B (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0)
    (proj : ∀ q, ⟪V (movedPoint Ψ i q),movedNormal Ψ i q⟫ = g q)
    (M : Plane → Space) :
    Load.Side (movedPoint Ψ i) M (B ∘ movedPoint Ψ i) g (Ψ '' core i.R i.z) (frozen V B) := by
  refine ⟨frozen_mem cv cb (ci.image Ψ.continuous) (image_mono subset_closure),?_⟩
  intro u cu _ _
  obtain ⟨c,d⟩ := frozen_div cv cb cu
  rw [d,r.gauss i oi axis ci c,r.frozen_flux i cv cb tan proj cu,neg_neg]
  rfl

/-- Shell work has opposite signs at the two interfaces. A test vanishing on
one face removes its contribution without restricting the displacement there. -/
theorem RegularMove.frozen_shell (r : RegularMove Ψ) (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z) (ci : IsCompact (closure (core i.R i.z)))
    (co : IsCompact (closure (core o.R o.z))) (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (cv : ContDiff ℝ 1 V) (cb : ContDiff ℝ 1 B)
    (ti : ∀ q, ⟪B (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0)
    (to' : ∀ q, ⟪B (movedPoint Ψ o q),movedNormal Ψ o q⟫ = 0)
    (pi : ∀ q, ⟪V (movedPoint Ψ i q),movedNormal Ψ i q⟫ = g q)
    (po : ∀ q, ⟪V (movedPoint Ψ o q),movedNormal Ψ o q⟫ = h q) :
    let D := Ψ '' (core o.R o.z \ core i.R i.z)
    Load.Side (movedPoint Ψ i) (movedPoint Ψ o) (B ∘ movedPoint Ψ i) g D (frozen V B) ∧
    Load.Side (movedPoint Ψ o) (movedPoint Ψ i) (B ∘ movedPoint Ψ o) h D (frozen V B) := by
  intro D
  have mem : MemLp (frozen V B) 2 (volume.restrict D) :=
    frozen_mem cv cb (co.image Ψ.continuous) (image_mono (sdiff_subset.trans subset_closure))
  have op (j : CurvedFace) : IsOpen (core j.R j.z) :=
    j.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have ck (j : CurvedFace) : ContDiff ℝ 1 (movedPoint Ψ j) :=
    (r.smooth.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 15)).comp j.ak.contDiff
  have pair (u : Space → ℝ) (cu : ContDiff ℝ 2 u) :
      (∫ x in D, ⟪frozen V B x,gradient u x⟫) =
        movedFlux Ψ i (fun y => cross (cross (V y) (B y)) (gradient u y)) -
        movedFlux Ψ o (fun y => cross (cross (V y) (B y)) (gradient u y)) := by
    obtain ⟨c,d⟩ := frozen_div cv cb cu
    rw [d,r.div_change ((op o).measurableSet.diff (op i).measurableSet) c]
    exact shell_gauss i o oi oo ci co axis nest
      (flux_divergence (r.smooth.of_le (by norm_num)) r.invert c).1
  refine ⟨⟨mem,?_⟩,⟨mem,?_⟩⟩
  · intro u cu _ z
    have va := Load.zero_trace (A := B ∘ movedPoint Ψ o) (ck o)
      (fun q => r.tangent_vector o q (to' q)) cu z h
    rw [pair u cu,r.frozen_flux i cv cb ti pi cu,r.frozen_flux o cv cb to' po cu]
    simp only [Function.comp_apply] at va ⊢
    rw [va, neg_zero, sub_zero, neg_sq]
  · intro u cu _ z
    have va := Load.zero_trace (A := B ∘ movedPoint Ψ i) (ck i)
      (fun q => r.tangent_vector i q (ti q)) cu z g
    rw [pair u cu,r.frozen_flux i cv cb ti pi cu,r.frozen_flux o cv cb to' po cu]
    simp only [Function.comp_apply] at va ⊢
    rw [va, neg_zero, zero_sub, neg_neg]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

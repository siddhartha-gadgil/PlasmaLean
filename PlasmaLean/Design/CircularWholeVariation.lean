/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFlowDerivative
public import PlasmaLean.Design.CircularLiouville
public import Mathlib.Analysis.ODE.ExistUnique

/-! # A single variational flow on the whole time axis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.FlowVariation
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : ℝ → E →L[ℝ] E}

def FundamentalOn (A J : ℝ → E →L[ℝ] E) (T : ℝ) : Prop :=
  J 0 = ContinuousLinearMap.id ℝ E ∧
    ∀ t ∈ Icc (-T) T, HasDerivAt J ((A t).comp (J t)) t

theorem agree {J K : ℝ → E →L[ℝ] E} {R S t : ℝ} (ca : Continuous A)
    (j : FundamentalOn A J R) (k : FundamentalOn A K S)
    (ht : |t| ≤ R) (hs : |t| ≤ S) : J t = K t := by
  by_cases h : t = 0
  · rw [h,j.1,k.1]
  have pos := abs_pos.mpr h
  let I := Icc (-|t|) |t|
  obtain ⟨M,hm⟩ := (isCompact_Icc (a := -|t|) (b := |t|)).exists_bound_of_continuousOn
    ca.continuousOn
  let L : NNReal := ⟨|M|,abs_nonneg _⟩
  let F := fun u (z : E →L[ℝ] E) => (A u).comp z
  have lip (u : ℝ) (hu : u ∈ Ioo (-|t|) |t|) : LipschitzWith L (F u) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    have sub : F u x - F u y = (A u).comp (x-y) := by ext; simp [F]
    rw [sub]
    exact ((A u).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right
      ((hm u (Ioo_subset_Icc_self hu)).trans (le_abs_self _)) (norm_nonneg _))
  have dj (u) (hu : u ∈ I) := j.2 u (Icc_subset_Icc (neg_le_neg ht) ht hu)
  have dk (u) (hu : u ∈ I) := k.2 u (Icc_subset_Icc (neg_le_neg hs) hs hu)
  exact ODE_solution_unique_of_mem_Icc (s := fun _ => univ) (v := F) (f := J) (g := K)
    (fun u hu => (lip u hu).lipschitzOnWith) (show (0:ℝ) ∈ Ioo (-|t|) |t| from
      ⟨neg_lt_zero.mpr pos,pos⟩)
    (fun u hu => (dj u hu).continuousAt.continuousWithinAt)
    (fun u hu => dj u (Ioo_subset_Icc_self hu)) (fun _ _ => mem_univ _)
    (fun u hu => (dk u hu).continuousAt.continuousWithinAt)
    (fun u hu => dk u (Ioo_subset_Icc_self hu)) (fun _ _ => mem_univ _)
    (j.1.trans k.1.symm) (show t ∈ I from ⟨neg_abs_le _,le_abs_self _⟩)

theorem whole [CompleteSpace E] (ca : Continuous A) :
    ∃ J : ℝ → E →L[ℝ] E, J 0 = ContinuousLinearMap.id ℝ E ∧
      ∀ t, HasDerivAt J ((A t).comp (J t)) t := by
  have local_sol (t : ℝ) : ∃ J, FundamentalOn A J (|t|+1) :=
    fundamental (by positivity) ca.continuousOn
  choose K hk using local_sol
  let J : ℝ → E →L[ℝ] E := fun t => K t t
  refine ⟨J,(hk 0).1,?_⟩
  intro t
  have near : J =ᶠ[𝓝 t] K t := by
    filter_upwards [continuous_abs.continuousAt.eventually
      (gt_mem_nhds (show |t| < |t|+1 by linarith))] with u hu
    exact agree (J := K u) (t := u) ca (hk u) (hk t) (by linarith) (le_of_lt hu)
  exact ((hk t).2 t ⟨by linarith [neg_abs_le t],by linarith [le_abs_self t]⟩
    ).congr_of_eventuallyEq near


/-- One operator-valued trajectory realizes all forward time derivatives
with respect to launch data, and satisfies the variational ODE on ℝ. -/
theorem launch [CompleteSpace E] {f : E → E} {φ : ℝ → E → E}
    (hf : ContDiff ℝ 1 f)
    (joint : Continuous (fun p : ℝ × E => φ p.1 p.2))
    (start : ∀ x, φ 0 x = x)
    (ode : ∀ x t, HasDerivAt (fun u => φ u x) (f (φ t x)) t) (x : E) :
    ∃ J : ℝ → E →L[ℝ] E, J 0 = ContinuousLinearMap.id ℝ E ∧
      (∀ t, HasDerivAt J ((fderiv ℝ f (φ t x)).comp (J t)) t) ∧
      ∀ t, 0 ≤ t → HasFDerivAt (φ t) (J t) x := by
  let A := fun t => fderiv ℝ f (φ t x)
  have ca : Continuous A := (hf.continuous_fderiv one_ne_zero).comp
    (joint.comp (continuous_id.prodMk continuous_const))
  obtain ⟨J,j0,dj⟩ := whole ca
  refine ⟨J,j0,dj,?_⟩
  intro t ht
  obtain ⟨K,k0,dk,var⟩ := autonomous hf joint start ode x ht
  have eq := agree (t := t) (R := t) (S := t) (J := J) (K := K) ca
    ⟨j0,fun u _ => dj u⟩ ⟨k0,var⟩ (abs_of_nonneg ht).le (abs_of_nonneg ht).le
  rw [eq]
  exact dk

end PlasmaLean.Circular.FlowVariation

namespace PlasmaLean.Circular.Liouville

theorem jac_variation {J : ℝ → Phase →L[ℝ] Phase} {t : ℝ} {A : Phase →L[ℝ] Phase}
    (h : HasDerivAt J (A.comp (J t)) t) (i j : Fin 6) :
    HasDerivAt (fun u => jac (J u) i j) ((jac A * jac (J t)) i j) t := by
  have e : jac A * jac (J t) = jac (A.comp (J t)) :=
    (LinearMap.toMatrix'_comp A.toLinearMap (J t).toLinearMap).symm
  rw [e]
  have d := h.clm_apply (hasDerivAt_const t (Pi.single j (1:ℝ) : Phase))
  simp only [map_zero, add_zero] at d
  simp only [jac, LinearMap.toMatrix'_apply]
  exact hasDerivAt_pi.mp d i

end PlasmaLean.Circular.Liouville

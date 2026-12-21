/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform concavity in the state variables near a parameter value -/

public section
namespace PlasmaLean.Circular
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem smooth_state_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : ℝ × E → F} {p : ℝ × E} {n : ℕ} (h : ContDiffAt ℝ (n+1) J p) :
    ContDiffAt ℝ n (fun z : ℝ × E => fderiv ℝ (fun x => J (z.1,x)) z.2) p := by
  have df : ContDiffAt ℝ n (fderiv ℝ J) p := h.fderiv_right le_rfl
  let L := ContinuousLinearMap.inr ℝ ℝ E
  apply (df.clm_comp (contDiffAt_const (c := L))).congr_of_eventuallyEq
  filter_upwards [h.eventually (by simp)] with z hz
  have dx : HasFDerivAt (fun x : E => (z.1,x)) L z.2 := by
    exact (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id _)
  exact ((hz.differentiableAt (by simp)).hasFDerivAt.comp z.2 dx).fderiv

theorem uniform_concavity [FiniteDimensional ℝ E] {J : ℝ × E → ℝ} {a : ℝ}
    (cf : ∀ n : ℕ, ContDiffAt ℝ n J (a,0))
    (neg : ∀ u : E, u ≠ 0 → fderiv ℝ (fderiv ℝ (fun x => J (a,x))) 0 u u < 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ z in 𝓝 (a,(0:E)), ∀ u : E,
      fderiv ℝ (fderiv ℝ (fun x => J (z.1,x))) z.2 u u ≤ -m*‖u‖^2 := by
  let H := fun z : ℝ × E => fderiv ℝ (fderiv ℝ (fun x => J (z.1,x))) z.2
  let p := (a,(0:E))
  have c : ContinuousAt H p := by
    have h : ContDiffAt ℝ ((1:ℕ)+1) J p := by simpa [p,one_add_one_eq_two] using cf 2
    have b := smooth_state_deriv (n := 1) h
    exact (smooth_state_deriv (n := 0) (by simpa using b :
      ContDiffAt ℝ ((0:ℕ)+1)
        (fun z : ℝ × E => fderiv ℝ (fun x => J (z.1,x)) z.2) p)).continuousAt
  let S := {w : ((ℝ × E) × ℝ) × E | H w.1.1 w.2 w.2 < -w.1.2}
  have sub : {(p,(0:ℝ))} ×ˢ Metric.sphere (0:E) 1 ⊆ interior S := by
    rintro ⟨q,u⟩ ⟨hq,hu⟩
    change q = (p,0) at hq
    subst q
    rw [Metric.mem_sphere,dist_zero_right] at hu
    have ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
    have hc : ContinuousAt (fun w : ((ℝ × E) × ℝ) × E => H w.1.1 w.2 w.2) ((p,0),u) :=
      ((c.comp (f := fun w : ((ℝ × E) × ℝ) × E => w.1.1) (x := ((p,0),u)) (by fun_prop)).clm_apply continuousAt_snd).clm_apply
        continuousAt_snd
    apply mem_interior_iff_mem_nhds.mpr
    exact hc.eventually_lt (g := fun w => -w.1.2) (by fun_prop) (by simpa [H,p] using neg u ne)
  obtain ⟨U,V,ho,_,hU,hV,hS⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) isOpen_interior sub
  obtain ⟨B,hB,D,hD,hd⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds (hU (mem_singleton _)))
  obtain ⟨m,hm,hpos⟩ := Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hD)
    (self_mem_nhdsWithin (s := Ioi (0:ℝ))))
  refine ⟨m,hpos,?_⟩
  filter_upwards [hB] with z hz
  intro u
  by_cases hu : u = 0
  · simp [hu]
  let v := ‖u‖⁻¹ • u
  have hv : v ∈ Metric.sphere (0:E) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hu
  have q : H z v v < -m := interior_subset (hS
    (show ((z,m),v) ∈ U ×ˢ V from ⟨hd ⟨hz,hm⟩,hV hv⟩))
  have e : ‖u‖ • v = u := smul_inv_smul₀ (norm_ne_zero_iff.mpr hu) _
  change H z u u ≤ _
  calc
    H z u u = H z (‖u‖ • v) (‖u‖ • v) := by rw [e]
    _ = H z v v * ‖u‖^2 := by simp [smul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right q.le (sq_nonneg _)

end PlasmaLean.Circular

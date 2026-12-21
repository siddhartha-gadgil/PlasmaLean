/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # The Hessian from directional quadratic asymptotics -/

public section
namespace PlasmaLean.Circular
open Filter
open scoped Topology

theorem quadratic_hessian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : E → ℝ} {u : E} {a : ℝ} (smooth : ContDiffAt ℝ 2 J 0)
    (lim : Tendsto (fun e : ℝ => (J (e • u) - J 0)/e^2) (𝓝[≠] 0) (𝓝 a)) :
    fderiv ℝ J 0 u = 0 ∧ fderiv ℝ (fderiv ℝ J) 0 u u = 2*a := by
  let F := fun e : ℝ => J (e • u) - J 0
  let D := fun e : ℝ => fderiv ℝ J (e • u) u
  let H := fderiv ℝ (fderiv ℝ J) 0 u u
  have du (x : ℝ) : HasDerivAt (fun e : ℝ => e • u) u x := by
    simpa using (hasDerivAt_id' x).smul_const u
  have df (x : ℝ) (hx : ContDiffAt ℝ 2 J (x • u)) : HasDerivAt F (D x) x :=
    ((hx.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x (du x)).sub_const _
  have d0 := df 0 (by simpa)
  have tx : Tendsto (fun e : ℝ => e) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have zero : D 0 = 0 := by
    have h := lim.mul tx
    rw [mul_zero] at h
    apply tendsto_nhds_unique d0.tendsto_slope_zero
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    simp only [F,zero_add,zero_smul,sub_self,sub_zero,smul_eq_mul]
    field_simp
  have dd : HasDerivAt D H 0 := by
    have c : ContDiffAt ℝ 1 (fderiv ℝ J) ((0:ℝ) • u) := by
      rw [zero_smul]
      exact smooth.fderiv_right (by norm_num)
    have h := (c.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 (du 0)
    simpa only [Function.comp_def,zero_smul,map_zero,add_zero,D,H] using
      h.clm_apply (hasDerivAt_const 0 u)
  have quotient : Tendsto (fun e => D e / (2*e)) (𝓝[≠] 0) (𝓝 (H/2)) := by
    apply (dd.tendsto_slope_zero.div_const 2).congr'
    filter_upwards with x
    rw [zero_add,zero,sub_zero,smul_eq_mul]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have t : Tendsto (fun e : ℝ => e • u) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (du 0).continuousAt.continuousWithinAt (s := {0}ᶜ) |>.tendsto
  have h : Tendsto (fun e : ℝ => F e / e^2) (𝓝[≠] 0) (𝓝 (H/2)) := by
    refine HasDerivAt.lhopital_zero_nhdsNE ?_ ?_ ?_ ?_ ?_ quotient
    · exact (t.eventually (smooth.eventually (by norm_num))).mono df
    · exact Eventually.of_forall fun x => by simpa using hasDerivAt_pow 2 x
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
      exact mul_ne_zero two_ne_zero hx
    · simpa [F] using (d0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto F (𝓝[≠] 0) (𝓝 (F 0)))
    · simpa using tx.pow 2
  have e := tendsto_nhds_unique h lim
  exact ⟨by simpa [D] using zero,show H = 2*a by linarith⟩

end PlasmaLean.Circular

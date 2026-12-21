/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Common inward directions for local defining functions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Boundary

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem slope {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hz : f x = 0) (v : E) :
    Tendsto (fun t : ℝ => t⁻¹ * f (x + t • v)) (𝓝[>] 0) (𝓝 (fderiv ℝ f x v)) := by
  have d : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have df := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have h := (HasFDerivAt.comp_hasDerivAt (l := f) 0 (l' := fderiv ℝ f x)
    (by simpa using df) d).tendsto_slope_zero_right
  simpa [Function.comp_def,hz] using h

/-- Every defining function with the same positive side has positive derivative
along a common ray. This prevents cancellation when gluing local equations. -/
theorem inward {U : Set E} {x : E}
    (h : ∃ f : E → ℝ, ContDiffAt ℝ 2 f x ∧ f x = 0 ∧ fderiv ℝ f x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, 0 < f y ↔ y ∈ U) :
    ∃ v : E, ∀ f : E → ℝ, ContDiffAt ℝ 2 f x → f x = 0 → fderiv ℝ f x ≠ 0 →
      (∀ᶠ y in 𝓝 x, 0 < f y ↔ y ∈ U) → 0 < fderiv ℝ f x v := by
  obtain ⟨g,hg,zg,ng,pg⟩ := h
  obtain ⟨v,hv⟩ : ∃ v, 0 < fderiv ℝ g x v := by
    by_contra! bad
    exact ng (ContinuousLinearMap.ext fun v =>
      le_antisymm (bad v) (by simpa using bad (-v)))
  refine ⟨v,?_⟩
  intro f hf zf nf pf
  have pos (w : E) (hw : 0 < fderiv ℝ g x w) : 0 ≤ fderiv ℝ f x w := by
    have t : Tendsto (fun t : ℝ => x + t • w) (𝓝[>] 0) (𝓝 x) := by
      simpa [ContinuousWithinAt, Pi.add_def] using (continuous_const.add (continuous_id'.smul continuous_const) :
        Continuous (fun t : ℝ => x + t • w)).continuousWithinAt
        (s := Ioi 0) (x := 0)
    apply ge_of_tendsto (slope hf zf w)
    filter_upwards [self_mem_nhdsWithin, (slope hg zg w).eventually (lt_mem_nhds hw),
      t.eventually pg, t.eventually pf] with a ha h b c
    have p := inv_pos.mpr (show 0 < a from ha)
    exact (mul_pos p (c.mpr (b.mp (pos_of_mul_pos_right h p.le)))).le
  apply lt_of_le_of_ne (pos v hv)
  intro e
  have loc : IsLocalMin (fderiv ℝ f x) v := by
    filter_upwards [(fderiv ℝ g x).continuous.continuousAt.eventually
      (lt_mem_nhds hv)] with w hw
    exact e.ge.trans (pos w hw)
  exact nf (loc.hasFDerivAt_eq_zero (fderiv ℝ f x).hasFDerivAt)

end PlasmaLean.Circular.Boundary

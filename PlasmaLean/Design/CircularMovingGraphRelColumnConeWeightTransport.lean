/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnConeWeightReflect

/-! # Finite speed weights supported on contracting spacetime cones -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal


open Real
variable {T r α : ℝ} {c : Space} {ψ : ℝ × Space → ℝ}

theorem coneHalf_transport (c : Space) (r α t : ℝ) (x v : Space) (hv : ‖v‖ ≤ 1) :
    fderiv ℝ (coneHalf c r α) (t,x) (1,v) ≤ -α * coneHalf c r α (t,x) := by
  let Z := fun s : ℝ => (t+s,x+s • v)
  have d : HasDerivAt Z (1,v) 0 := by
    simpa [Z] using (((hasDerivAt_id' (0:ℝ)).const_add t).prodMk
      (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x))
  have anti : Antitone (coneBase c r ∘ Z) := by
    intro u w huw
    refine coneBase_dec c r (add_le_add_right huw t) ?_
    rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,← sub_smul,norm_smul,
      Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr huw),neg_sub]
    exact mul_le_of_le_one_right (sub_nonneg.mpr huw) hv
  have g := ((coneBase_smooth c r).differentiable one_ne_zero (Z 0)).hasFDerivAt.comp_hasDerivAt 0 d
  have h := ((coneHalf_smooth c r α).differentiable one_ne_zero (Z 0)).hasFDerivAt.comp_hasDerivAt 0 d
  have j := ((((hasDerivAt_id' (0:ℝ)).const_add t).const_mul (-α)).exp.mul g)
  have u := h.unique j
  have n := anti.deriv_nonpos (x:=0)
  rw [g.deriv] at n
  simp only [Function.comp_apply,Z,add_zero,zero_smul,mul_one] at n u
  rw [u,coneHalf]
  dsimp only
  nlinarith [mul_nonpos_of_nonpos_of_nonneg n (exp_pos (-α*t)).le]

theorem rayWeight_of_transport (pa : 0 ≤ α) (c : ContDiff ℝ 1 ψ)
    (k : HasCompactSupport ψ) (p : ∀ z, 0 ≤ ψ z)
    (d : ∀ t ∈ Ioo 0 T, ∀ x v, ‖v‖ ≤ 1 → fderiv ℝ ψ (t,x) (1,v) ≤ -α * ψ (t,x)) :
    RayWeight T ψ := by
  refine ⟨c.continuous,k,p,?_⟩
  intro σ h x
  let Z := fun t : ℝ => shiftLine σ (t,x)
  have a (t : ℝ) : HasDerivAt Z (1,σ • axis) t := by
    simpa [Z,shiftLine] using (hasDerivAt_id' t).prodMk
      ((((hasDerivAt_id' t).const_mul σ).smul_const axis).const_add x)
  have g (t : ℝ) := ((c.differentiable one_ne_zero (Z t)).hasFDerivAt.comp_hasDerivAt t (a t))
  have u : Differentiable ℝ (ψ ∘ Z) := fun t => (g t).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) u.continuous.continuousOn
    u.differentiableOn ?_
  rw [interior_Icc]
  intro t ht
  erw [(g t).deriv]
  have b : ‖σ • axis‖ ≤ 1 := by rwa [norm_smul,axis_norm,mul_one,Real.norm_eq_abs]
  exact (d t ht (Z t).2 _ b).trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr pa) (p _))
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column

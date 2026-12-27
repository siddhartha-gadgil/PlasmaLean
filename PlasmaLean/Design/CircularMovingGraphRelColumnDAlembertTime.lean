/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnProject
public import PlasmaLean.Design.CircularMovingGraphPlanarFields
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothPatch

/-! # Time derivative of a smoothed Maxwell solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology
open scoped ContDiff
namespace Kernel

variable (k : Kernel)

def probe (x : Space) (v : Fiber) (y : Space) := k.f (x-y) • v

theorem probe_reg (x : Space) (v : Fiber) :
    ContDiff ℝ 1 (k.probe x v) ∧ HasCompactSupport (k.probe x v) := by
  refine ⟨((k.smooth.of_le (by simp)).comp (contDiff_const.sub contDiff_id)).smul contDiff_const,?_⟩
  exact (k.compact.comp_homeomorph (Homeomorph.subLeft x)).smul_right

theorem probe_part (x : Space) (v : Fiber) (y : Space) (i : Fin 3) :
    curlPart i (k.probe x v) y = - (fderiv ℝ k.f (x-y) (coord i)) • block (coord i) v := by
  have d := ((k.smooth.differentiable (by simp) (x-y)).hasFDerivAt.comp y
    ((hasFDerivAt_const (𝕜:=ℝ) x y).sub (hasFDerivAt_id _))).smul_const v
  unfold curlPart
  change block (coord i) (fderiv ℝ (fun y => k.f (x-y) • v) y (coord i)) = _
  erw [d.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,zero_sub]
  change block (coord i) (fderiv ℝ k.f (x-y) (-coord i) • v) = _
  rw [map_neg]
  change blockL _ _ = _
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul]
  rfl

theorem probe_int (U : State) (x d : Space) :
    Integrable (fun y => fderiv ℝ k.f (x-y) d • U y) := by
  have m := ((k.smooth.continuous_fderiv (by simp)).comp
    (continuous_const (y := x) |>.sub continuous_id)).clm_apply (continuous_const (y := d))
  refine (((k.slope_mem x).integrable_mul (Lp.memLp U).norm).mul_const ‖d‖).mono'
    (m.aestronglyMeasurable.smul (Lp.aestronglyMeasurable U)) ?_
  filter_upwards with y
  rw [norm_smul,Pi.mul_apply,mul_right_comm _ ‖U y‖]
  exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)

theorem probe_inner (U : State) (x : Space) (v : Fiber) (i : Fin 3) :
    (∫ y, inner ℂ (U y) (curlPart i (k.probe x v) y)) =
      -inner ℂ (curlPart i (k.observe U) x) v := by
  rw [curlPart, k.observe_deriv, symm,← inner_conj_symm (∫ y, _) _,← integral_inner (k.probe_int U x _),← integral_conj,← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  rw [inner_conj_symm,probe_part,neg_smul,inner_neg_right,← Complex.coe_smul,← Complex.coe_smul,
    inner_smul_right,inner_smul_left,Complex.conj_ofReal]

theorem time_pair (U : State) {g : ℝ → State} (c : Continuous g) (t : ℝ)
    (x : Space) (v : Fiber) :
    HasDerivAt (fun s => inner ℂ (k.observe (forced U g s) x) v)
      (inner ℂ (k.observe (g t) x + curlFull (k.observe (forced U g t)) x) v) t := by
  obtain ⟨a,b⟩ := k.probe_reg x v
  have d := curl_reg a b
  have n : MemLp (curlFull (k.probe x v)) 2 volume :=
    (((d 0).1.add (d 1).1).add (d 2).1).memLp_of_hasCompactSupport
      (((d 0).2.add (d 1).2).add (d 2).2)
  have e : ∀ᵐ y, k.shift x v y = k.probe x v y := by
    filter_upwards [k.shift_ae x v] with y h
    rw [h,probe,← k.even (x-y),neg_sub]
  have w := weak U c (classical_graph a b e n.coeFn_toLp) t
  have z (V : State) : inner ℂ V (k.shift x v) = inner ℂ (k.observe V x) v := by
    rw [← inner_conj_symm, k.observe_pair, inner_conj_symm]
  simp_rw [z] at w
  have l (V : State) : inner ℂ V (n.toLp _) = -inner ℂ (curlFull (k.observe V) x) v := by
    have j (i : Fin 3) : Integrable (fun y => inner ℂ (V y) (curlPart i (k.probe x v) y)) :=
      by
        have m : MemLp (curlPart i (k.probe x v)) 2 volume := (d i).1.memLp_of_hasCompactSupport (d i).2
        refine (L2.integrable_inner V (m.toLp _)).congr ?_
        filter_upwards [m.coeFn_toLp] with y h
        rw [h]
    rw [L2.inner_def]
    refine Eq.trans (integral_congr_ae (g := fun y => inner ℂ (V y)
      (curlFull (k.probe x v) y)) (n.coeFn_toLp.mono fun _ h => congrArg _ h)) ?_
    simp only [curlFull,Pi.add_apply,inner_add_right,inner_add_left]
    erw [integral_add ((j 0).add (j 1)) (j 2),integral_add (j 0) (j 1),
      probe_inner,probe_inner,probe_inner]
    abel
  rw [l,sub_neg_eq_add,← inner_add_left] at w
  exact w

theorem time_derivative (U : State) {g : ℝ → State} (c : Continuous g) (t : ℝ)
    (x : Space) :
    HasDerivAt (fun s => k.observe (forced U g s) x)
      (k.observe (g t) x + curlFull (k.observe (forced U g t)) x) t := by
  let L : Fiber ≃L[ℝ] (Fin 6 → ℂ) := (WithLp.linearEquiv 2 ℝ (Fin 6 → ℂ)).toContinuousLinearEquiv
  have h : HasDerivAt (fun s => L (k.observe (forced U g s) x))
      (L (k.observe (g t) x + curlFull (k.observe (forced U g t)) x)) t := by
    apply hasDerivAt_pi.mpr
    intro i
    have y := (k.time_pair U c t x (EuclideanSpace.single i 1)).star
    simpa only [Complex.star_def, inner_conj_symm, EuclideanSpace.inner_single_left,
      map_one,one_mul] using! y
  exact L.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

end Kernel
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup

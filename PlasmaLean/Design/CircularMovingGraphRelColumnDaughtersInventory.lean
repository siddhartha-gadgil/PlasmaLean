/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnConeWeightReflect
public import PlasmaLean.Design.CircularMovingGraphRelDaughterSmooth
public import PlasmaLean.Design.CircularMovingGraphRelDaughterConstants
public import PlasmaLean.Design.CircularMovingGraphRelLocalCell

/-! # Classical laboratory daughter profiles from the common loss and birth process -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric Real
open scoped RealInnerProductSpace ContDiff NNReal ENNReal
open Kernel Kernel.Local

variable {b t : ℝ} {F : ℝ → Space → ℝ}

/-- Zero initial inventory with transfer rate b and laboratory production F. -/
def daughter (b : ℝ) (F : ℝ → Space → ℝ) (t : ℝ) (p : Space) :=
  exp (-(b*t)) * ∫ s in (0:ℝ)..t, exp (b*s) * F s p

theorem daughter_smooth (b : ℝ) (cf : ContDiff ℝ 1 (Function.uncurry F)) :
    ContDiff ℝ 1 (Function.uncurry (daughter b F)) := by
  let g := fun z : ℝ × Space => fun u : ℝ => exp (b*(u*z.1)) * F (u*z.1) z.2
  have c : ContDiff ℝ 1 (Function.uncurry g) := by
    have h : ContDiff ℝ 1 (fun z : (ℝ × Space) × ℝ => z.2*z.1.1) :=
      contDiff_snd.mul contDiff_fst.fst
    exact (contDiff_const.mul h).exp.mul (cf.comp (h.prodMk contDiff_fst.snd))
  have e : Function.uncurry (daughter b F) =
      fun z : ℝ × Space => exp (-(b*z.1)) * (z.1 * ∫ u in Icc (0:ℝ) 1, g z u) := by
    funext z
    have h := intervalIntegral.smul_integral_comp_mul_right
      (a:=0) (b:=1) (fun s => exp (b*s) * F s z.2) z.1
    rw [smul_eq_mul,zero_mul,one_mul,intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc] at h
    exact congrArg (exp (-(b*z.1)) * ·) h.symm
  rw [e]
  exact (contDiff_const.mul contDiff_fst).neg.exp.mul (contDiff_fst.mul
    (ContDiff.parametric_integral (n:=1) (f:=g) isCompact_Icc Subset.rfl
      isCompact_Icc.measure_lt_top.ne c))

theorem daughter_deriv (b t : ℝ) (cf : Continuous (Function.uncurry F)) (x : Space) :
    HasDerivAt (fun s => daughter b F s x) (F t x - b * daughter b F t x) t := by
  have h : Continuous (fun s => exp (b*s) * F s x) :=
    (continuous_const.mul continuous_id).rexp.mul
      (cf.comp (continuous_id.prodMk continuous_const))
  have d := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have g := ((((hasDerivAt_id' t).const_mul b).neg).exp.mul d)
  convert g using 1
  · rfl
  simp only [Pi.neg_apply]
  unfold daughter
  have e := exp_neg (b*t)
  rw [e]
  field_simp
  ring

theorem daughter_off (b : ℝ) {K : Set Space}
    (s : ∀ u, Function.support (F u) ⊆ K) {x : Space} (h : x ∉ K) :
    daughter b F t x = 0 := by
  have e (u) : F u x = 0 := by
    by_contra hx
    exact h (s u hx)
  simp [daughter,e]

theorem daughter_test (b : ℝ) (cf : Continuous (Function.uncurry F)) (ht : 0 ≤ t)
    {g : Space → ℝ} (cg : Continuous g) (sg : HasCompactSupport g) :
    (∫ x, daughter b F t x * g x) =
      exp (-(b*t)) * ∫ s in (0:ℝ)..t, exp (b*s) * ∫ x, F s x * g x := by
  let k := fun s x => exp (-(b*t)) * (exp (b*s) * (F s x * g x))
  have c : Continuous (Function.uncurry k) := continuous_const.mul
    ((continuous_const.mul continuous_fst).rexp.mul (cf.mul (cg.comp continuous_snd)))
  have i : Integrable (Function.uncurry k)
      ((volume.restrict (Icc (0:ℝ) t)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    change IntegrableOn _ _ _
    rw [← integrable_indicator_iff (measurableSet_Icc.prod MeasurableSet.univ)]
    have j : IntegrableOn (Function.uncurry k) (Icc (0:ℝ) t ×ˢ tsupport g)
        (volume.prod volume) :=
      c.continuousOn.integrableOn_compact (isCompact_Icc.prod sg.isCompact)
    rw [← integrable_indicator_iff (measurableSet_Icc.prod sg.isCompact.measurableSet)] at j
    refine j.congr (ae_of_all _ fun z => ?_)
    by_cases h : z.2 ∈ tsupport g
    · simp [Set.indicator,mem_prod,h]
    have u : g z.2 = 0 := by
      by_contra v
      exact h (subset_tsupport _ v)
    simp [Set.indicator,mem_prod,h,k,Function.uncurry,u]
  simp only [daughter,intervalIntegral.integral_of_le ht,← integral_Icc_eq_integral_Ioc,
    mul_assoc,← integral_mul_const,← integral_const_mul]
  exact (integral_integral_swap i).symm
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffMagnetic
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothUnit
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffTest
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffSphere
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
public import Mathlib.Analysis.Fourier.LpSpace

/-! # The even Maxwell propagator and longitudinal correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

open Metric Real
open scoped RealInnerProductSpace
namespace Kirchhoff

open Kernel
open Vacuum
open scoped ContDiff

theorem triangle {f : ℝ → ℝ → ℂ} (c : Continuous (Function.uncurry f)) {t : ℝ}
    (p : 0 ≤ t) :
    IntervalIntegrable (fun s => ∫ r in (0:ℝ)..(t-s), f s r) volume 0 t ∧
    (∫ s in (0:ℝ)..t, ∫ r in (0:ℝ)..(t-s), f s r) =
    ∫ s in (0:ℝ)..t, ∫ y in (0:ℝ)..s, f y (t-s) := by
  let D := Ioc 0 t
  let R := {x : ℝ × ℝ | x.1+x.2 ≤ t}
  let F := R.indicator (Function.uncurry f)
  have m : MeasurableSet R := measurableSet_le (by fun_prop) measurable_const
  have i : Integrable F ((volume.restrict D).prod (volume.restrict D)) := by
    rw [Measure.prod_restrict]
    exact ((c.continuousOn.integrableOn_compact
      ((isCompact_Icc (a:=0) (b:=t)).prod (isCompact_Icc (a:=0) (b:=t)))).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).indicator m
  have l (s) (hs : s ∈ D) : (∫ r in D, F (s,r)) = ∫ r in (0:ℝ)..(t-s), f s r := by
    have a (r) : F (s,r) = (Iic (t-s)).indicator (f s) r := by
      simp only [F,R,indicator,mem_ofPred,mem_Iic,le_sub_iff_add_le,Function.uncurry,add_comm]
    simp_rw [a]
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2),integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioc_inter_Iic,inf_eq_right.mpr
        (sub_le_self t hs.1.le)]
  have b (r) (hr : r ∈ D) : (∫ s in D, F (s,r)) = ∫ s in (0:ℝ)..(t-r), f s r := by
    have a (s) : F (s,r) = (Iic (t-r)).indicator (fun s => f s r) s := by
      simp only [F,R,indicator,mem_ofPred,mem_Iic,le_sub_iff_add_le,Function.uncurry]
    simp_rw [a]
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hr.2),integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioc_inter_Iic,inf_eq_right.mpr
        (sub_le_self t hr.1.le)]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le p]
    exact i.integral_prod_left.congr ((ae_restrict_mem measurableSet_Ioc).mono l)
  have z := intervalIntegral.integral_comp_sub_left (a:=0) (b:=t)
    (fun r => ∫ s in (0:ℝ)..(t-r), f s r) t
  simp only [sub_sub_cancel,sub_self,sub_zero] at z
  rw [z,intervalIntegral.integral_of_le p,intervalIntegral.integral_of_le p,
    ← setIntegral_congr_fun measurableSet_Ioc l,← setIntegral_congr_fun measurableSet_Ioc b]
  exact integral_integral_swap i


def signal (U W : State) (r : ℝ) :=
  ((r:ℂ)/(4*π)) * ∫ θ : Ray, inner ℂ U (moved (r • (θ:Space)) W) ∂sphereLaw

theorem signal_cont {g : ℝ → State} (c : Continuous g) (W : State) :
    Continuous (Function.uncurry fun s r => signal (g s) W r) := by
  let f (x : ℝ × ℝ) (θ : Ray) := inner ℂ (g x.1) (moved (x.2 • (θ:Space)) W)
  have cf : Continuous (Function.uncurry f) :=
    (c.comp (continuous_fst.comp continuous_fst)).inner
      (moved_cont.comp ((show Continuous (fun x : (ℝ × ℝ) × Ray => x.1.2 • (x.2:Space))
        by fun_prop).prodMk continuous_const))
  have a := continuous_parametric_integral_of_continuous (μ:=sphereLaw) cf isCompact_univ
  rw [Measure.restrict_univ] at a
  exact (show Continuous (fun x : ℝ × ℝ => (x.2:ℂ)/(4*π)) by fun_prop).mul a

theorem inner_time {g : ℝ → State} (c : Continuous g) (W : State) (s : ℝ) :
    (∫ y in (0:ℝ)..s, inner ℂ (g y) W) = inner ℂ (∫ y in (0:ℝ)..s, g y) W := by
  let L := Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ W).restrictScalars ℝ)
  have a (v : State) : inner ℂ v W = L v := (inner_conj_symm _ _).symm
  simp_rw [a]
  exact L.intervalIntegral_comp_comm (c.intervalIntegrable _ _)

theorem signal_time {g : ℝ → State} (c : Continuous g) (W : State) (s r : ℝ) :
    (∫ y in (0:ℝ)..s, signal (g y) W r) = signal (∫ y in (0:ℝ)..s, g y) W r := by
  let f (y : ℝ) (θ : Ray) := inner ℂ (g y) (moved (r • (θ:Space)) W)
  have a : Continuous (Function.uncurry f) :=
    (c.comp continuous_fst).inner
      (moved_cont.comp ((show Continuous (fun x : ℝ × Ray => r • (x.2:Space))
        by fun_prop).prodMk continuous_const))
  have i : Integrable (Function.uncurry f) ((volume.restrict (uIoc 0 s)).prod sphereLaw) := by
    rw [← Measure.restrict_univ (μ:=sphereLaw),Measure.prod_restrict]
    exact (a.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_univ)).mono_set
      (prod_mono uIoc_subset_uIcc Subset.rfl)
  unfold signal
  rw [intervalIntegral.integral_const_mul,intervalIntegral_integral_swap i]
  unfold f
  simp_rw [inner_time c]

end Kirchhoff
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup

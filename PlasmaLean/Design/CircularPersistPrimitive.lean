/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistComplex
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Vertical primitive of the density on a variable band -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

open MeasureTheory

def primitive (ρ : Plane → ℝ) (f : ℝ → ℝ) (q : Plane) :=
  ∫ s in f q.1..q.2, ρ (q.1,s)

theorem primitive_regular {ρ : Plane → ℝ} {f : ℝ → ℝ} {r : ℝ}
    (af : AnalyticOnNhd ℝ f univ) (a : AnalyticOnNhd ℝ ρ (band f r))
    {q : Plane} (m : q ∈ band f r) :
    ContDiffAt ℝ 1 (primitive ρ f) q ∧ fderiv ℝ (primitive ρ f) q (0,1) = ρ q := by
  have cf : ContDiff ℝ 1 f := af.contDiff
  have op := band_open cf.continuous r
  let F (y : Plane) (t : ℝ) := ρ (y.1,(y.2-f y.1)*t+f y.1)
  have eq : primitive ρ f = fun y => (y.2-f y.1) * ∫ t in Ioc (0:ℝ) 1, F y t := by
    funext y
    simpa only [primitive,F,mul_zero,zero_add,mul_one,sub_add_cancel,smul_eq_mul,
      intervalIntegral.integral_of_le zero_le_one] using
      (intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
        (fun t => ρ (y.1,t)) (y.2-f y.1) (f y.1)).symm
  have reg : ContDiffOn ℝ 1 (Function.uncurry F) (band f r ×ˢ Icc (0:ℝ) 1) := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    have mem : (y.1,(y.2-f y.1)*t+f y.1) ∈ band f r := by
      change |(y.2-f y.1)*t+f y.1-f y.1| < r
      rw [add_sub_cancel_right,abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans_lt hy
    exact ((a _ mem).contDiffAt.comp (y,t)
      (f := fun p : Plane × ℝ => (p.1.1,(p.1.2-f p.1.1)*p.2+f p.1.1))
      (by fun_prop)).contDiffWithinAt
  have hi := ContDiffOn.parametric_integral (μ := volume) (f := F) (𝕜 := ℝ)
    (n := 1) op isCompact_Icc Ioc_subset_Icc_self reg measure_Ioc_lt_top.ne
  have sm : ContDiffAt ℝ 1 (primitive ρ f) q := by
    rw [eq]
    exact (contDiffAt_snd.sub (cf.contDiffAt.comp q contDiffAt_fst)).mul
      (hi.contDiffAt (op.mem_nhds m))
  refine ⟨sm,?_⟩
  let U := {t : ℝ | (q.1,t) ∈ band f r}
  have ou : IsOpen U := op.preimage (continuous_const.prodMk continuous_id)
  have c : ContinuousOn (fun t => ρ (q.1,t)) U := by
    intro t ht
    exact ((a (q.1,t) ht).continuousAt.comp
      (f := fun t => (q.1,t)) (by fun_prop)).continuousWithinAt
  have sub : uIcc (f q.1) q.2 ⊆ U := by
    intro t ht
    change |t-f q.1| < r
    have b := abs_lt.mp (show |q.2-f q.1| < r from m)
    rcases mem_uIcc.mp ht with h|h <;> rw [abs_lt] <;> constructor <;> linarith [h.1,h.2]
  have ft := intervalIntegral.integral_hasDerivAt_right (c.mono sub).intervalIntegrable
    (c.stronglyMeasurableAtFilter ou q.2 m) (c.continuousAt (ou.mem_nhds m))
  have line : HasDerivAt (fun t : ℝ => (q.1,t)) ((0,1) : Plane) q.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have df : HasFDerivAt (primitive ρ f) (fderiv ℝ (primitive ρ f) q) (q.1,q.2) :=
    (sm.differentiableAt one_ne_zero).hasFDerivAt
  exact (df.comp_hasDerivAt q.2 line).unique ft

end PlasmaLean.Circular.Construction.Flow.Persist

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTimeChain
public import PlasmaLean.Design.CircularMovingGraphRelColumnEntropyDerivative

/-! # The time term of the two-point entropy calculation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

variable {T x y : ℝ} {f r g s ψ θ θ' : ℝ → ℝ}

def functional (ψ θ : ℝ → ℝ) (η : ℝ) (z : ℝ × ℝ × ℝ) :=
  ψ z.1 * θ ((z.2.2-z.2.1)/η)

theorem functional_diff (p : ContDiff ℝ 1 ψ) (c : ContDiff ℝ 1 θ) (η : ℝ) :
    ContDiff ℝ 1 (functional ψ θ η) := by
  unfold functional
  fun_prop

theorem functional_deriv (p : ContDiff ℝ 1 ψ) (c : ContDiff ℝ 1 θ)
    (d : ∀ v, HasDerivAt θ (θ' v) v) (η t u v h k : ℝ) :
    fderiv ℝ (functional ψ θ η) (t,u,v) (1,h,k) =
      deriv ψ t * θ ((v-u)/η) + ψ t * (θ' ((v-u)/η) * ((k-h)/η)) := by
  let U (a : ℝ) := u + a*h
  let V (a : ℝ) := v + a*k
  let A (a : ℝ) := t+a
  have hu : HasDerivAt U h 0 := by simpa [U] using
    (((hasDerivAt_id' (0:ℝ)).mul_const h).const_add u)
  have hv : HasDerivAt V k 0 := by simpa [V] using
    (((hasDerivAt_id' (0:ℝ)).mul_const k).const_add v)
  have ha : HasDerivAt A 1 0 := (hasDerivAt_id' (0:ℝ)).const_add t
  have l := ha.prodMk (hu.prodMk hv)
  have e := ((functional_diff p c η).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 l
  have m := (((p.differentiable one_ne_zero _).hasDerivAt.comp (0:ℝ) ha).mul
    ((d _).comp (0:ℝ) ((hv.sub hu).div_const η)))
  have j := e.unique m
  simpa only [U,V,A,Pi.sub_apply,Function.comp_apply,zero_mul,add_zero,mul_one] using j

namespace Trace

theorem test (a : Trace T x f r) (b : Trace T y g s)
    (p : ContDiff ℝ 1 ψ) (e : ψ T = 0) (c : ContDiff ℝ 1 θ)
    (d : ∀ v, HasDerivAt θ (θ' v) v) (η : ℝ) :
    let D := fun t => (g t - f t)/η
    let W := fun t => deriv ψ t * θ (D t) + ψ t * (θ' (D t) * ((s t-r t)/η))
    IntegrableOn W (Ioc 0 T) ∧
      (∫ t in Ioc 0 T, W t) = -(ψ 0 * θ ((y-x)/η)) := by
  have j := a.pair b (functional_diff p c η)
  simp only at j
  simp_rw [functional_deriv p c d] at j
  simpa only [functional,e,zero_mul,zero_sub] using j

theorem entropy (a : Trace T x f r) (b : Trace T y g s)
    (p : ContDiff ℝ 1 ψ) (e : ψ T = 0) {R : ℝ} (h : 0 < R) (η : ℝ) :
    let D := fun t => (g t - f t)/η
    let W := fun t => deriv ψ t * phi R (D t) + ψ t * (n R (D t) * ((s t-r t)/η))
    IntegrableOn W (Ioc 0 T) ∧
      (∫ t in Ioc 0 T, W t) = -(ψ 0 * phi R ((y-x)/η)) := by
  have c : ContDiff ℝ 1 (phi R) := by
    rw [contDiff_iff_contDiffAt]
    exact fun d => ((phi_smooth h d).comp d (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (by simp)
  exact a.test b p e c (phi_d h) η

theorem zero (T : ℝ) (h : 0 ≤ T) : Trace T 0 0 0 := by
  refine ⟨h,integrable_zero _ _ _,⟨0,le_rfl,by simp⟩,?_⟩
  filter_upwards with t
  simp [representative,prefixIntegral]

theorem square (a : Trace T x f r) (p : ContDiff ℝ 1 ψ) (e : ψ T = 0) :
    let W := fun t => deriv ψ t * (f t)^2 + ψ t * (2*f t * r t)
    IntegrableOn W (Ioc 0 T) ∧ (∫ t in Ioc 0 T, W t) = -(ψ 0 * x^2) := by
  have c : ContDiff ℝ 1 (fun x : ℝ => x^2) := by fun_prop
  have d (v : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*v) v := by
    simpa using! (hasDerivAt_id' v).pow 2
  simpa only [Pi.zero_apply,sub_zero,div_one] using ((zero T a.time).test a p e c d 1)

end Trace

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

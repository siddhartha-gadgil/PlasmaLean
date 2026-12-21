/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularCutDerivative
public import PlasmaLean.Design.CircularUniformTail
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Interpolating derivative bounds by a Dirichlet cutoff -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Set Real MeasureTheory Filter
open scoped Topology Interval

private theorem kernel_derivative (S : Kernel) {f : ℝ → Plane}
    (cf : ContDiff ℝ 1 f) (x : ℝ) :
    HasDerivAt (S.apply f) (S.apply (deriv f) x) x := by
  let F := fun z t => S.k t • f (z+t)
  let G := fun z t => S.k t • deriv f (z+t)
  have ck := S.cont
  have c := cf.continuous
  have d := cf.continuous_deriv le_rfl
  have cF (z : ℝ) : Continuous (F z) := by unfold F; fun_prop
  have cG : Continuous (Function.uncurry G) := by unfold Function.uncurry G; fun_prop
  have cg : Continuous (G x) := cG.comp ((continuous_const (y := x)).prodMk continuous_id)
  have compact := (isCompact_closedBall x 1).prod (isCompact_uIcc (a := 0) (b := 2*π))
  obtain ⟨M,hM⟩ := compact.exists_bound_of_continuousOn cG.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => M)
    (Metric.closedBall_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun z => (cF z).aestronglyMeasurable)
    ((cF x).intervalIntegrable ..) cg.aestronglyMeasurable
    (Eventually.of_forall fun t ht z hz => hM (z,t) ⟨hz,uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const ?_).2
  filter_upwards with t _ z _
  exact (((cf.differentiable one_ne_zero (z+t)).hasDerivAt).comp_add_const z t).const_smul (S.k t)

/-- Differentiation commutes with smoothing in the original parametrization. -/
theorem Kernel.commute (S : Kernel) (j : ℕ) {f : ℝ → Plane} (cf : ContDiff ℝ j f) :
    iteratedDeriv j (S.apply f) = S.apply (iteratedDeriv j f) := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ] at cf
    have d : deriv (S.apply f) = S.apply (deriv f) :=
      funext fun x => (kernel_derivative S (cf.of_le (by simp)) x).deriv
    rw [iteratedDeriv_succ',iteratedDeriv_succ',d,ih cf.deriv']

private theorem regular (m j : ℕ) {f : ℝ → Plane}
    (cf : ContDiff ℝ (↑(m+j : ℕ)) f) : ContDiff ℝ m (iteratedDeriv j f) := by
  induction j generalizing f with
  | zero => simpa using cf
  | succ j ih =>
    rw [← Nat.add_assoc, Nat.cast_add, Nat.cast_one] at cf
    rw [iteratedDeriv_succ']
    exact ih cf.deriv'

/-- Control a derivative by the smoothed low modes and the uniform tail of
the differentiated input, with the cutoff freely chosen. -/
theorem interpolate (m j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {f : ℝ → Plane} {M B : ℝ},
    ContDiff ℝ (↑(m+2+j : ℕ)) f → Function.Periodic f (2*π) →
    (∀ t, ‖iteratedDeriv (m+2+j) f t‖ ≤ M) → (∀ t, ‖f t‖ ≤ B) →
    ∀ (N : ℕ) (t : ℝ), ‖iteratedDeriv j f t‖ ≤
      3*((N:ℝ)+1)^(j+1)*B + C*M/((N:ℝ)+1)^m := by
  obtain ⟨C,hc,tail⟩ := uniform_tail m
  refine ⟨C,hc,?_⟩
  intro f M B cf pf high low N t
  have cd := regular (m+2) j cf
  have pd : Function.Periodic (iteratedDeriv j f) (2*π) := by
    intro x
    have he := iteratedDeriv_comp_add_const j f (2*π)
    rw [show (fun z => f (z+2*π)) = f from funext pf] at he
    exact congrFun he.symm x
  have eq : iteratedDeriv (m+2) (iteratedDeriv j f) = iteratedDeriv (m+2+j) f := by
    rw [iteratedDeriv_eq_iterate,iteratedDeriv_eq_iterate,iteratedDeriv_eq_iterate,
      Function.iterate_add_apply deriv (m+2) j]
  have b := tail cd pd (M := M) (by rw [eq]; exact high) N t
  have cj : ContDiff ℝ j f := cf.of_le (by exact_mod_cast Nat.le_add_left j (m+2))
  have a := cut_derivative N j cf.continuous pf low t
  rw [Kernel.commute _ _ cj] at a
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add b a)

end PlasmaLean.Circular.Construction.Flow.CircleEquation

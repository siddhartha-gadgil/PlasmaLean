/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingJet

/-! # The polynomial diffusion chain rule on a closed space of tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition


namespace Jet
open Polynomial
variable {Z : Type} (a : Z → ℝ) (u : Jet Z)

def compose (p : ℝ[X]) : Jet Z :=
  (fun x => p.eval (u.1 x),
   fun x => (derivative p).eval (u.1 x) * u.2.1 x +
     (derivative (derivative p)).eval (u.1 x) * bracket a u u x,
   fun x i => (derivative p).eval (u.1 x) * u.2.2 x i)

theorem compose_const (c : ℝ) : compose a u (C c) = c • constant 1 := by
  ext x i <;> simp [compose,constant]

theorem compose_add (p q : ℝ[X]) :
    compose a u (p+q) = compose a u p + compose a u q := by
  ext x i <;> simp [compose] <;> ring

theorem compose_step (p : ℝ[X]) :
    compose a u (p*X) = product a (compose a u p) u := by
  ext x i <;> simp [compose,product,bracket,derivative_mul,Fin.sum_univ_three] <;> ring

end Jet

theorem Closed.chain {Z : Type} {a : Z → ℝ} {T : Tests Z}
    (p : Closed T a) {u : Jet Z} (h : u ∈ T) (q : Polynomial ℝ) : Jet.compose a u q ∈ T := by
  induction q using Polynomial.induction_on with
  | C c => rw [Jet.compose_const]; exact T.smul_mem c p.one
  | add f g u v => rw [Jet.compose_add]; exact T.add_mem u v
  | monomial n c b => rw [pow_succ,← mul_assoc,Jet.compose_step]; exact p.mul _ b _ h

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

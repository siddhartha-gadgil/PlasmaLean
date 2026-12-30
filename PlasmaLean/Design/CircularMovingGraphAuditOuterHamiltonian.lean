/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingMetricBudget
public import PlasmaLean.Design.CircularMovingGraphAuditSecantResult

/-! # Uniform moving Hamiltonians on a common complex strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace OuterAudit

open MetricSheet
variable {t m M β s C : ℝ}

def H (S : MetricSheet t m M β) (z : Angles) (P : ℂ) := S.H z (z.1,P)
def V (S : MetricSheet t m M β) (z : Angles) (P : ℂ) := S.V z (z.1,P)
def Q (S : MetricSheet t m M β) (z : Angles) (P : ℂ) := S.bend z (z.1,P)

/-- Complex Hamiltonian and its first two complex momentum derivatives. -/
structure Holomorphic (S : MetricSheet t m M β) (z : Angles) (P : ℂ) : Prop where
  joint : DifferentiableAt ℂ (Function.uncurry (H S)) (z,P)
  first : HasDerivAt (H S z) (V S z P) P
  second : HasDerivAt (V S z) (Q S z P) P

theorem holomorphic {S : MetricSheet t m M β} {z : Angles} {P : ℂ}
    (h : S.HolAt z (z.1,P)) : Holomorphic S z P := by
  have a := HolAt.along (Z := Prod.fst) (W := fun p : Angles × ℂ => (p.1.1,p.2))
    (p := (z,P)) h differentiableAt_fst (by fun_prop)
  have b : HasDerivAt (fun u : ℂ => (z.1,u)) (0,1) P :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  obtain ⟨c,d,e,f⟩ := h.deriv
  refine ⟨a.1,?_,?_⟩
  · unfold V
    rw [← e]
    exact c.hasFDerivAt.comp_hasDerivAt P b
  unfold Q
  rw [← f]
  exact d.hasFDerivAt.comp_hasDerivAt P b

/-- The analytic estimates use the same constant for the radius, suprema,
and Lipschitz seminorms throughout the window. -/
structure Strip (S : ℝ → MetricSheet t m M β) (W : Set ℝ) (s C : ℝ) : Prop where
  hol : ∀ x ∈ W, ∀ z ∈ strip s, ∀ P : ℂ, ‖P‖ < 1/C →
    Holomorphic (S x) z P ∧ ‖H (S x) z P‖ ≤ C
  lip : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ strip s, ∀ P : ℂ, ‖P‖ < 1/C →
    ‖H (S x) z P - H (S y) z P‖ ≤ C*|x-y|
  center : ∀ x ∈ W, ∀ z ∈ strip s,
    ‖H (S x) z 0‖ ≤ C*t ∧ ‖V (S x) z 0 - (x:ℂ)‖ ≤ C*t
  difference : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ strip s,
    ‖H (S x) z 0 - H (S y) z 0‖ ≤ C*t*|x-y| ∧
    ‖(V (S x) z 0 - (x:ℂ)) - (V (S y) z 0 - (y:ℂ))‖ ≤ C*t*|x-y|

end OuterAudit
end PlasmaLean.Circular.CoilControl.Newton

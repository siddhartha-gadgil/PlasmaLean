/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingSlope

/-! # Diffusion tests carrying value, generator and angular first derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition


/-- The three slots store a value, its space-time generator and the
three infinitesimal rotation derivatives. -/
abbrev Jet (X : Type) := (X → ℝ) × (X → ℝ) × (X → Fin 3 → ℝ)

abbrev Tests (X : Type) := Submodule ℝ (Jet X)

namespace Jet
variable {X : Type} (a : X → ℝ) (u v w : Jet X)

def constant (c : ℝ) : Jet X := (fun _ => c,0,0)

/-- Polarization of the angular quadratic form. -/
def bracket (x : X) : ℝ := a x * ∑ i, u.2.2 x i * v.2.2 x i

def product : Jet X :=
  (fun x => u.1 x * v.1 x,
   fun x => u.1 x * v.2.1 x + v.1 x * u.2.1 x + 2 * bracket a u v x,
   fun x i => u.1 x * v.2.2 x i + v.1 x * u.2.2 x i)

theorem comm : product a u v = product a v u := by
  ext x i <;> simp [product,bracket,Fin.sum_univ_three] <;> ring

theorem add : product a (u+v) w = product a u w + product a v w := by
  ext x i <;> simp [product,bracket,Fin.sum_univ_three] <;> ring

theorem smul (c : ℝ) : product a (c • u) v = c • product a u v := by
  ext x i <;> simp [product,bracket,Fin.sum_univ_three] <;> ring

theorem nonneg (b : ∀ x, 0 ≤ a x) (x : X) : 0 ≤ bracket a u u x :=
  mul_nonneg (b x) (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))

end Jet

structure Closed {X : Type} (T : Tests X) (a : X → ℝ) : Prop where
  one : Jet.constant 1 ∈ T
  mul : ∀ u ∈ T, ∀ v ∈ T, Jet.product a u v ∈ T

theorem closed_span {X : Type} {a : X → ℝ} {S : Set (Jet X)}
    (one : Jet.constant 1 ∈ S) (mul : ∀ u ∈ S, ∀ v ∈ S, Jet.product a u v ∈ S) :
    Closed (Submodule.span ℝ S) a := by
  let T := Submodule.span ℝ S
  have m (u : Jet X) (p : u ∈ S) (v : Jet X) (q : v ∈ T) : Jet.product a v u ∈ T := by
    induction q using Submodule.span_induction with
    | mem v h => exact Submodule.subset_span (mul _ h _ p)
    | zero => simp [Jet.product,Jet.bracket]; exact T.zero_mem
    | add v w _ _ h k => rw [Jet.add]; exact T.add_mem h k
    | smul c v _ h => rw [Jet.smul]; exact T.smul_mem c h
  refine ⟨Submodule.subset_span one,?_⟩
  intro u p v q
  induction p using Submodule.span_induction with
  | mem u h => rw [Jet.comm]; exact m _ h _ q
  | zero => simp [Jet.product,Jet.bracket]; exact T.zero_mem
  | add u w _ _ h k => rw [Jet.add]; exact T.add_mem h k
  | smul c u _ h => rw [Jet.smul]; exact T.smul_mem c h

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

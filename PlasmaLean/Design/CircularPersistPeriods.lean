/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistLabels
public import PlasmaLean.Design.CircularPersistStraight

/-! # Periods of the inverse winding coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {B : Plane → Space} {t x r b : ℝ} {g : Plane → ℝ} {V : Set Space} {W : Space → Space}

theorem label_periods (a : WindingTrace (torusMap R z) B t x r b)
    (right : ∀ q : Plane, a.A (g q,q.2) = q.1)
    (left : ∀ q : Plane, g (a.A q,q.2) = q.1) :
    (∀ s u, g (s+2*π,u) = g (s,u)+2*π) ∧ (∀ s u, g (s,u+2*π) = g (s,u)) := by
  constructor
  · intro s u
    have e := left (g (s,u)+2*π,u)
    rw [a.px,right (s,u)] at e
    exact e
  · intro s u
    have e := left (g (s,u),u+2*π)
    rw [a.pu,right (s,u)] at e
    exact e

theorem labels_injective (h : IrrationalTorus p R z ι)
    (a : WindingTrace (torusMap R z) B t x r b)
    (right : ∀ q : Plane, a.A (g q,q.2) = q.1)
    {s u : ℝ} (e : torusMap R z (g (s,0),0) = torusMap R z (g (u,0),0)) :
    ∃ n : ℤ, u = s + n • (2*π) := by
  obtain ⟨n,_,eq⟩ := h.2.2.1 _ _ e
  have f : g (u,0) = g (s,0) + n • (2*π) := by
    simpa [mul_comm] using congrArg Prod.fst eq
  have per : Function.Periodic (fun y => a.A (y,0) - y) (2*π) := by
    intro y
    dsimp
    rw [a.px,add_sub_add_right_eq_sub]
  have k := per.zsmul n (g (s,0))
  rw [← f,right (u,0),right (s,0)] at k
  exact ⟨n,by dsimp at k; linarith⟩

end Persist

end PlasmaLean.Circular.Construction.Flow

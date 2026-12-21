/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCollarTorus

/-! # Uniqueness of the continued vacuum germ around an entire compact surface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Cauchy

open Metric

theorem collar_unique {K : Plane → Space} (ds : Differentiable ℝ K)
    (imm : ∀ p, Function.Injective (fderiv ℝ K p))
    {B C : Space → Space} {Ω : Set Space} (v : VacuumField Ω B) (w : VacuumField Ω C)
    (eq : ∀ x, B (K x) = C (K x)) {δ : ℝ}
    (inside : thickening δ (range K) ⊆ Ω) :
    EqOn B C (thickening δ (range K)) := by
  intro p hp
  obtain ⟨y,⟨x,rfl⟩,d⟩ := Metric.mem_thickening_iff.mp hp
  have sub : ball (K x) δ ⊆ Ω := by
    intro z hz
    exact inside (Metric.mem_thickening_iff.mpr ⟨K x,mem_range_self _,mem_ball.mp hz⟩)
  exact vacuum_agree (convex_ball _ _).isPreconnected (v.mono isOpen_ball sub)
    (w.mono isOpen_ball sub) ds imm (mem_ball_self (lt_of_le_of_lt dist_nonneg d))
    (Eventually.of_forall eq) (mem_ball.mpr d)

end Cauchy

end PlasmaLean.Circular.Construction.Flow

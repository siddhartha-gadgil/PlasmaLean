/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSolidFilled

/-! # The two standard product descriptions of the open cell and its boundary -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace Solid

variable {R z S w : ℝ → ℝ → ℝ} {a t u : ℝ} {x y : ℂ}

open TauCeti

/-- The interior in product notation. -/
def open_model : (ball (0:ℂ) 1 × Circle) ≃ₜ inside where
  toFun p := ⟨(⟨p.1,ball_subset_closedBall p.1.property⟩,p.2),mem_ball_zero_iff.mp p.1.property⟩
  invFun p := (⟨p.val.1,mem_ball_zero_iff.mpr p.property⟩,p.val.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The very component used by the calculation is an open disk times a circle. -/
theorem Filled.open_homeomorph (f : Filled R z) :
    Nonempty ((ball (0:ℂ) 1 × Circle) ≃ₜ core R z) := by
  obtain ⟨Φ,h,k,_⟩ := f
  rw [← k]
  exact ⟨open_model.trans (h.isEmbedding.homeomorphImage inside)⟩

/-- The angular pair itself furnishes a homeomorphism onto the frontier of
the trapped region. The marked angles are retained pointwise. -/
theorem Filled.frontier_homeomorph (f : Filled R z) :
    ∃ e : (Circle × Circle) ≃ₜ frontier (core R z),
      ∀ a t, (e (Circle.exp a,Circle.exp t) : Space) = torusMap R z (a,t) := by
  obtain ⟨Φ,h,_,_,k,q⟩ := f
  let G := Φ ∘ SolidTorus.boundaryInclusion
  have eq : range G = frontier (core R z) := by
    rw [k]
    apply Subset.antisymm
    · rintro _ ⟨⟨v,w⟩,rfl⟩
      obtain ⟨a,rfl⟩ := Circle.exp_surjective v
      obtain ⟨t,rfl⟩ := Circle.exp_surjective w
      exact ⟨(a,t),(q a t).symm⟩
    rintro _ ⟨⟨a,t⟩,rfl⟩
    exact ⟨(Circle.exp a,Circle.exp t),q a t⟩
  have emb : IsEmbedding G := h.isEmbedding.comp SolidTorus.isEmbedding_boundaryInclusion
  refine ⟨emb.toHomeomorph.trans (Homeomorph.setCongr eq),fun a t => ?_⟩
  exact q a t

end Solid
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

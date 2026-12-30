/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewResponseLinear

/-! # Bounded vacuum response on every admissible displacement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

namespace Response

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

theorem agreement (a : Motion i o Ψ) :
    extension u (motion u a) = responseMap u a := by
  change selected u (motion u a) = response u a
  apply sub_eq_zero.mp
  apply separate (compact u)
  · intro Z c m
    rw [inner_sub_left,pair u _ Z c m,(ambient u a).1 Z c m,
      face_pair u c (surface_ae (labels a u.reg u.ref.oo).2.2.1.continuous)]
    exact sub_self _
  intro z hz
  rw [inner_sub_left,vanishes u _ z hz,(ambient u a).2 z hz,sub_self]

theorem extension_least (g : heights o) : WallResponse v H W g.1 (extension u g) :=
  selected_least u g

/-- A single equilibrium-dependent norm constant bounds the extension on
the half-order space and the original projected response for every motion. -/
theorem vacuum_response :
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ g : heights o, WallResponse v H W g.1 (extension u g) ∧
        ‖extension u g‖ ≤ L * √(o.loadHalf g.1)) ∧
      ∀ a : Motion i o Ψ, extension u (motion u a) = responseMap u a ∧
        ‖responseMap u a‖ ≤ L * √(o.loadHalf (last a)) := by
  have bd (g : heights o) :
      ‖extension u g‖ ≤ (bounded u).choose * √(o.loadHalf g.1) :=
    ((bounded u).choose_spec.2 g.1 g.2).choose_spec.2
  refine ⟨_,(bounded u).choose_spec.1,fun g => ⟨extension_least u g,bd g⟩,?_⟩
  intro a
  refine ⟨agreement u a,?_⟩
  have h := bd (motion u a)
  rw [agreement] at h
  exact h.trans_eq (congrArg (fun y : ℝ => (bounded u).choose * √y)
    (label_cost o (labels a u.reg u.ref.oo).2.2.1.continuous))

end Response
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingSplit

/-! # Conditional terminal and occupation measures for forward diffusion tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition

variable {X : Type} [MeasurableSpace X] {A B M : Measure X}
    {P Q : Measure (X × X)} {π : Measure (X × Bool × X)} {T : Tests X} {a : X → ℝ}

/-- A single pair of finite laws for all initial Borel observations and
all tests. The occupation law is indexed by the starting point. -/
structure Slab (T : Tests X) (A B M : Measure X) (P Q : Measure (X × X)) : Prop where
  finite : IsFiniteMeasure P
  finite_occ : IsFiniteMeasure Q
  initial : P.map Prod.fst = A
  final : P.map Prod.snd = B
  occupation : Q.map Prod.snd = M
  conditioned : ∀ u ∈ T, ∀ w : X → ℝ, Measurable w → ∀ c : ℝ, (∀ x, ‖w x‖ ≤ c) →
    (∫ z, w z.1 * u.1 z.2 ∂P) - (∫ x, w x * u.1 x ∂A) =
      ∫ z, w z.1 * u.2.1 z.2 ∂Q

variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure B]

theorem Forward.conditioned (p : Forward T A B M)
    (v : Matched (relation T) A (tags B M) π) (u : Jet X) (h : u ∈ T)
    (w : X → ℝ) (i : Measurable w) (c : ℝ) (j : ∀ x, ‖w x‖ ≤ c) :
    (∫ z, w z.1 * u.1 z.2 ∂side π true) - (∫ x, w x * u.1 x ∂A) =
      ∫ z, w z.1 * u.2.1 z.2 ∂side π false := by
  have k : Integrable (Transition.marked u.1 (-u.2.1)) (π.map Prod.snd) :=
    v.final.symm ▸ (p.marked h).1
  have e := v.agrees _ _ (observe_mem h) w i c j
  have m : Integrable (fun z => w z.1 * Transition.marked u.1 (-u.2.1) z.2) π :=
    (k.comp_measurable measurable_snd).bdd_mul
      (i.comp measurable_fst).aestronglyMeasurable (Eventually.of_forall fun z => j z.1)
  rw [split_integral (p.regular _ h).1.measurable (p.regular _ h).2.1.neg i m] at e
  simp only [Pi.neg_apply,mul_neg,integral_neg] at e
  linarith

variable [SecondCountableTopology X] [T2Space X] [Nonempty X]
    [IsFiniteMeasure A] [IsFiniteMeasure M]

/-- The input consists of both initial plasma and births. Terminal mass
accounts for both removals and the final plasma. Nonnegative angular
diffusion makes it possible to condition on the full input state while
preserving the prescribed terminal and occupation measures. -/
theorem Forward.slab (p : Forward T A B M) (q : Closed T a) (b : ∀ x, 0 ≤ a x) :
    ∃ P Q, Slab T A B M P Q := by
  obtain ⟨π,v⟩ := (p.ordered q b).couple
  have := v.finite
  refine ⟨side π true,side π false,inferInstance,inferInstance,?_,
    side_map v.final true,side_map v.final false,p.conditioned v⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let g : C(X,ℝ) := ⟨f,f.continuous⟩
  have h := p.conditioned v _ q.one f f.continuous.measurable ‖g‖ g.norm_coe_le_norm
  rw [integral_map (f:=⇑f) measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
  simpa [Jet.constant,sub_eq_zero] using h

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

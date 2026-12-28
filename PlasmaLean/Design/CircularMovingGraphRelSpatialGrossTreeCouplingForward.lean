/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingDiffusion

/-! # Marking the terminal and occupation laws of a forward equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition

variable {X : Type} [MeasurableSpace X] {A B M : Measure X}
    {P Q : Measure (X × X)} {π : Measure (X × Bool × X)} {T : Tests X} {a : X → ℝ}

def tags (B M : Measure X) : Measure (Bool × X) :=
  B.map (Prod.mk true) + M.map (Prod.mk false)

instance [IsFiniteMeasure B] [IsFiniteMeasure M] : IsFiniteMeasure (tags B M) := by
  unfold tags
  infer_instance

theorem marked_meas {f g : X → ℝ} (j : Measurable f) (k : Measurable g) :
    Measurable (marked f g) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (j.comp measurable_snd) (k.comp measurable_snd)

theorem marked_integral {f g : X → ℝ} (j : Measurable f) (k : Measurable g)
    (l : Integrable f B) (m : Integrable g M) :
    Integrable (marked f g) (tags B M) ∧
    (∫ z, marked f g z ∂tags B M) = (∫ x, f x ∂B) + ∫ x, g x ∂M := by
  have b (t : Bool) : Measurable (Prod.mk t : X → Bool × X) :=
    measurable_const.prodMk measurable_id
  have c := marked_meas j k
  have p : Integrable (marked f g) (B.map (Prod.mk true)) :=
    (integrable_map_measure c.aestronglyMeasurable (b _).aemeasurable).mpr l
  have q : Integrable (marked f g) (M.map (Prod.mk false)) :=
    (integrable_map_measure c.aestronglyMeasurable (b _).aemeasurable).mpr m
  refine ⟨p.add_measure q,?_⟩
  rw [tags,integral_add_measure p q,integral_map (b _).aemeasurable c.aestronglyMeasurable,
    integral_map (b _).aemeasurable c.aestronglyMeasurable]
  rfl

variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure B]

/-- A weak forward equation with input, endpoint, and occupation measures.
Signed births and removals can be included in the first two measures. -/
structure Forward (T : Tests X) (A B M : Measure X) : Prop where
  regular : ∀ u ∈ T, Continuous u.1 ∧ Measurable u.2.1 ∧ Integrable u.2.1 M
  balance : ∀ u ∈ T, (∫ x, u.1 x ∂B) - (∫ x, u.1 x ∂A) = ∫ x, u.2.1 x ∂M

theorem Forward.marked (p : Forward T A B M) {u : Jet X} (w : u ∈ T) :
    Integrable (Transition.marked u.1 (-u.2.1)) (tags B M) ∧
    (∫ x, u.1 x ∂A) = ∫ z, Transition.marked u.1 (-u.2.1) z ∂tags B M := by
  obtain ⟨c,d,m⟩ := p.regular _ w
  obtain ⟨t,h⟩ := marked_integral c.measurable d.neg
    (B:=B) (c.integrable_of_hasCompactSupport (.of_compactSpace _)) m.neg
  refine ⟨t,?_⟩
  simp only [h,Pi.neg_apply,integral_neg]
  linarith [p.balance _ w]

variable [Nonempty X] [IsFiniteMeasure A] [IsFiniteMeasure M]

theorem Forward.ordered (p : Forward T A B M) (q : Closed T a) (b : ∀ x, 0 ≤ a x) :
    Ordered (relation T) A (tags B M) := by
  apply (q.maximum b (fun _ h => (p.regular _ h).1)).ordered
  · intro f g h
    obtain ⟨u,m,j⟩ := Submodule.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (u.1,Transition.marked u.1 (-u.2.1)) = (f,g) from j)
    exact ⟨(p.regular _ m).1,(p.marked m).1⟩
  intro f g h
  obtain ⟨u,m,j⟩ := Submodule.mem_map.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (u.1,Transition.marked u.1 (-u.2.1)) = (f,g) from j)
  exact (p.marked m).2

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

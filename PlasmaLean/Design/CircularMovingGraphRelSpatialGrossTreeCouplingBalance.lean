/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingSupport

/-! # Extending a weak balance from tensor tests to their linear span -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition

variable {X : Type} [MeasurableSpace X] {A B M : Measure X}
    {P Q : Measure (X × X)} {π : Measure (X × Bool × X)} {T : Tests X} {a : X → ℝ}

variable [TopologicalSpace X]

structure Balanced (A B M : Measure X) (u : Jet X) : Prop where
  cont : Continuous u.1
  meas : Measurable u.2.1
  start : Integrable u.1 A
  finish : Integrable u.1 B
  drift : Integrable u.2.1 M
  weak : (∫ x, u.1 x ∂B) - (∫ x, u.1 x ∂A) = ∫ x, u.2.1 x ∂M

theorem Balanced.add {u v : Jet X} (p : Balanced A B M u) (q : Balanced A B M v) :
    Balanced A B M (u+v) := by
  refine ⟨p.cont.add q.cont,p.meas.add q.meas,p.start.add q.start,
    p.finish.add q.finish,p.drift.add q.drift,?_⟩
  simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,integral_add p.start q.start,
    integral_add p.finish q.finish,integral_add p.drift q.drift]
  linarith [p.weak,q.weak]

theorem Balanced.scale {u : Jet X} (p : Balanced A B M u) (r : ℝ) :
    Balanced A B M (r • u) := by
  refine ⟨continuous_const.mul p.cont,measurable_const.mul p.meas,
    p.start.const_mul _,p.finish.const_mul _,p.drift.const_mul _,?_⟩
  change (∫ x, r * u.1 x ∂B) - (∫ x, r * u.1 x ∂A) = ∫ x, r * u.2.1 x ∂M
  rw [integral_const_mul,integral_const_mul,integral_const_mul,← mul_sub,p.weak]

theorem forward_span {S : Set (Jet X)} (p : ∀ u ∈ S, Balanced A B M u) :
    Forward (Submodule.span ℝ S) A B M := by
  have l (u : Jet X) (m : u ∈ Submodule.span ℝ S) : Balanced A B M u := by
    induction m using Submodule.span_induction with
    | mem v n => exact p _ n
    | zero =>
      exact ⟨continuous_const,measurable_const,integrable_zero _ _ _,integrable_zero _ _ _,
        integrable_zero _ _ _,by simp⟩
    | add u v _ _ h k => exact h.add k
    | smul r u _ h => exact h.scale _
  exact ⟨fun u m => ⟨(l u m).cont,(l u m).meas,(l u m).drift⟩,fun u m => (l u m).weak⟩

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

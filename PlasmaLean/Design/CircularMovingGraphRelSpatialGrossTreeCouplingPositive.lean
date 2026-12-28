/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPrices

/-! # The finite upper-envelope condition implies positivity of every quote -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {R : Relation X Y}
variable [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ]

theorem Ordered.positive (p : Ordered R μ ν) (q : quotes R μ ν)
    (z : 0 ≤ fieldMap R μ ν q) : 0 ≤ priceMap R μ ν q := by
  obtain ⟨c,m,b,l,e,h⟩ := q.property
  choose f g w d k using h
  have a (ε : ℝ) (u : 0 < ε) : -(∫ x, c x ∂μ) - μ.real univ * ε ≤ ∫ y, b y ∂ν := by
    let U (i : X) := {x | -c x - ε < -f i x}
    have o (i : X) : IsOpen (U i) :=
      isOpen_lt (m.neg.sub continuous_const) (p.regular _ _ (w i)).1.neg
    have v : univ ⊆ ⋃ i, U i := by
      intro x _
      apply mem_iUnion.mpr
      exact ⟨x,show -c x - ε < -f x x by rw [d]; exact sub_lt_self _ u⟩
    obtain ⟨S,s⟩ := isCompact_univ.elim_finite_subcover U o v
    have t := p.comparison S (fun i => -f i) (fun i => -g i) (fun i _ => R.neg_mem (w i))
      (fun x => -c x - ε) b (m.neg.sub continuous_const) l
      (by
        intro x
        obtain ⟨i,a,b⟩ := mem_iUnion₂.mp (s (mem_univ x))
        exact ⟨i,a,le_of_lt b⟩)
      (by
        intro i _ y
        have j : 0 ≤ q.val.1.val (i,y) := z (i,y)
        rw [k] at j
        change -g i y ≤ b y
        linarith)
    have i : Integrable c μ := m.integrable_of_hasCompactSupport (.of_compactSpace _)
    rwa [integral_sub (f:=fun x => -c x) i.neg (integrable_const _),
      integral_neg,integral_const,smul_eq_mul] at t
  have j : Continuous (fun ε => -(∫ x, c x ∂μ) - μ.real univ * ε) := by fun_prop
  have b₀ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have v := le_of_tendsto (j.continuousWithinAt (x:=0) (s:=Ioi 0)) (b₀.mono a)
  change 0 ≤ q.val.2
  rw [e]
  linarith

theorem fee_quoted (R : Relation X Y) (μ : Measure X) [IsFiniteMeasure μ]
    {b : Y → ℝ} (m : Integrable b ν) :
    (fee X b m,∫ y, b y ∂ν) ∈ quotes R μ ν := by
  refine ⟨0,continuous_const,b,m,by simp,?_⟩
  exact fun x => ⟨0,0,R.zero_mem,rfl,fun _ => (add_zero _).symm⟩

theorem Ordered.weighted_quoted (p : Ordered R μ ν)
    {f : X → ℝ} {g : Y → ℝ} (w : (f,g) ∈ R) (a : C(X,ℝ)) :
    (weighted a g (p.regular _ _ w).2,∫ x, a x * f x ∂μ) ∈ quotes R μ ν := by
  refine ⟨fun x => a x * f x,a.continuous.mul (p.regular _ _ w).1,
    0,integrable_zero _ _ _,by simp,?_⟩
  exact fun x => ⟨a x • f,a x • g,R.smul_mem (a x) w,rfl,fun _ => (zero_add _).symm⟩

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

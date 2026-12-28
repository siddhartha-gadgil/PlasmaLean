/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingStep

/-! # A binary maximum principle suffices for all conditional tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition


variable {X Y : Type} {R : Relation X Y}

/-- Smooth upper approximations on the input must carry only an arbitrarily
small one-sided error on the output. No bound on the individual outputs
is needed. -/
def MaxProperty (R : Relation X Y) : Prop :=
  ∀ f g, (f,g) ∈ R → ∀ h k, (h,k) ∈ R → ∀ ε : ℝ, 0 < ε →
  ∃ u v, (u,v) ∈ R ∧ (∀ x, max (f x) (h x) ≤ u x) ∧
    (∀ y, v y ≤ max (g y) (k y) + ε)

theorem MaxProperty.finite (p : MaxProperty R) {S : Finset X} (ne : S.Nonempty)
    {f : X → X → ℝ} {g : X → Y → ℝ} (m : ∀ i ∈ S, (f i,g i) ∈ R)
    {b : Y → ℝ} (j : ∀ i ∈ S, ∀ y, g i y ≤ b y) {ε : ℝ} (a : 0 < ε) :
    ∃ u v, (u,v) ∈ R ∧ (∀ i ∈ S, ∀ x, f i x ≤ u x) ∧ (∀ y, v y ≤ b y + ε) := by
  induction ne using Finset.Nonempty.cons_induction generalizing ε with
  | singleton i =>
    refine ⟨f i,g i,m i (Finset.mem_singleton_self _),?_ ,?_⟩
    · intro l w
      rw [Finset.mem_singleton.mp w]
      exact fun _ => le_rfl
    exact fun y => (j i (Finset.mem_singleton_self _) y).trans (le_add_of_nonneg_right a.le)
  | cons i S ni ne ih =>
    have r := half_pos a
    have e : i ∈ S.cons i ni := Finset.mem_cons.mpr (Or.inl rfl)
    have s : ∀ l ∈ S, l ∈ S.cons i ni := fun _ h => Finset.mem_cons.mpr (Or.inr h)
    obtain ⟨u,v,c,d,l⟩ := ih (fun i h => m i (s i h)) (fun i h => j i (s i h)) r
    obtain ⟨u',v',c',d',l'⟩ := p _ _ (m i e) _ _ c _ r
    refine ⟨u',v',c',?_,?_⟩
    · intro k h x
      rcases Finset.mem_cons.mp h with rfl | w
      · exact (le_max_left _ _).trans (d' x)
      exact (d k w x).trans ((le_max_right _ _).trans (d' x))
    intro y
    have q : max (g i y) (v y) ≤ b y + ε/2 :=
      max_le ((j i e y).trans (le_add_of_nonneg_right r.le)) (l y)
    linarith [l' y]

variable [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    [CompactSpace X] [OpensMeasurableSpace X] [Nonempty X]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem MaxProperty.ordered (p : MaxProperty R)
    (r : ∀ f g, (f,g) ∈ R → Continuous f ∧ Integrable g ν)
    (e : ∀ f g, (f,g) ∈ R → (∫ x, f x ∂μ) = ∫ y, g y ∂ν) :
    Ordered R μ ν := by
  refine ⟨r,?_⟩
  intro S f g m a b h k u j
  obtain ⟨i,l,_⟩ := u (Classical.arbitrary X)
  have a₁ : Integrable a μ := h.integrable_of_hasCompactSupport (.of_compactSpace _)
  have t (ε : ℝ) (s : 0 < ε) : (∫ x, a x ∂μ) ≤ (∫ y, b y ∂ν) + ν.real univ * ε := by
    obtain ⟨c,d,w,z,v⟩ := p.finite (S:=S) ⟨i,l⟩ m j s
    obtain ⟨c₁,d₁⟩ := r _ _ w
    calc
      _ ≤ ∫ x, c x ∂μ := by
        apply integral_mono a₁ (c₁.integrable_of_hasCompactSupport (.of_compactSpace _))
        intro x
        obtain ⟨i,h,g⟩ := u x
        exact g.trans (z i h x)
      _ = ∫ y, d y ∂ν := e _ _ w
      _ ≤ ∫ y, b y + ε ∂ν := integral_mono d₁ (k.add (integrable_const _)) v
      _ = _ := by rw [integral_add k (integrable_const _),integral_const,smul_eq_mul]
  have w : Continuous (fun ε => (∫ y, b y ∂ν) + ν.real univ * ε) := by fun_prop
  have z : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  simpa using ge_of_tendsto (w.continuousWithinAt (x:=0) (s:=Ioi 0)) (z.mono t)

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingSlab

/-! # Restricting forward tests to a compact phase window -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition

variable {X : Type} [MeasurableSpace X] {A B M : Measure X}
    {P Q : Measure (X × X)} {π : Measure (X × Bool × X)} {T : Tests X} {a : X → ℝ}

variable {Y : Type} [MeasurableSpace Y] {i : Y → X} {U V N : Measure Y}

def pull (i : Y → X) : Jet X →ₗ[ℝ] Jet Y where
  toFun u := (u.1 ∘ i,u.2.1 ∘ i,u.2.2 ∘ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem Closed.pullback (p : Closed T a) (i : Y → X) :
    Closed (T.map (pull i)) (a ∘ i) := by
  refine ⟨Submodule.mem_map_of_mem (f:=pull i) p.one,?_⟩
  rintro _ ⟨u,m,rfl⟩ _ ⟨v,n,rfl⟩
  exact Submodule.mem_map_of_mem (f:=pull i) (p.mul _ m _ n)

variable [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X]

theorem Forward.pullback (p : Forward T A B M)
    (c : Continuous i) (h : Measurable i)
    (j : U.map i = A) (k : V.map i = B) (l : N.map i = M) :
    Forward (T.map (pull i)) U V N := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨u,m,rfl⟩
    obtain ⟨v,w,b⟩ := p.regular _ m
    rw [← l] at b
    exact ⟨v.comp c,w.comp h,b.comp_measurable h⟩
  rintro _ ⟨u,m,rfl⟩
  obtain ⟨v,w,_⟩ := p.regular _ m
  have e := p.balance _ m
  rw [← j,← k,← l,integral_map h.aemeasurable v.aestronglyMeasurable,
    integral_map h.aemeasurable v.aestronglyMeasurable,
    integral_map h.aemeasurable w.aestronglyMeasurable] at e
  exact e

omit [TopologicalSpace Y] in
theorem Forward.push_slab (p : Forward T A B M)
    (h : Measurable i) (j : U.map i = A) (k : V.map i = B) (l : N.map i = M)
    {P Q : Measure (Y × Y)} (m : Slab (T.map (pull i)) U V N P Q) :
    Slab T A B M (P.map (Prod.map i i)) (Q.map (Prod.map i i)) := by
  have := m.finite
  have := m.finite_occ
  refine ⟨inferInstance,inferInstance,?_,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst (h.prodMap h),← j,← m.initial,Measure.map_map h measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd (h.prodMap h),← k,← m.final,Measure.map_map h measurable_snd]
    rfl
  · rw [Measure.map_map measurable_snd (h.prodMap h),← l,← m.occupation,Measure.map_map h measurable_snd]
    rfl
  intro u t w b C d
  obtain ⟨v,z,_⟩ := p.regular _ t
  have f : Measurable (fun x : X × X => w x.1 * u.1 x.2) :=
    (b.comp measurable_fst).mul (v.measurable.comp measurable_snd)
  have g : Measurable (fun x : X × X => w x.1 * u.2.1 x.2) :=
    (b.comp measurable_fst).mul (z.comp measurable_snd)
  have e : Measurable (fun x => w x * u.1 x) := b.mul v.measurable
  rw [← j,integral_map (h.prodMap h).aemeasurable f.aestronglyMeasurable,
    integral_map (h.prodMap h).aemeasurable g.aestronglyMeasurable,
    integral_map h.aemeasurable e.aestronglyMeasurable]
  exact m.conditioned _ (Submodule.mem_map_of_mem t) _ (b.comp h) C (fun x => d (i x))

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

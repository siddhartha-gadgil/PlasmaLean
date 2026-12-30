/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedDilateSheet

/-! # Pullback of stress and the full source law in physical coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge
namespace Mollifier
variable {r R L a b M : ℝ}
variable {I O : Set Space} {x y : Space} {μ : Measure Space} {V : Space → Space}

variable {u : Input} {w : ℝ}

/-- The input is specified at unit length, with the pressure and stress
already in kinetic units. The spatial change of variables introduces no
change of amplitude in either. In contrast, `source_law` below proves the
current gains the factor `L⁻¹` from the surface convolution itself. -/
def Input.dilate (u : Input) (L : ℝ) : Input where
  I := expand L u.I
  O := expand L u.O
  μ := surface L u.μ
  V := fun x => u.V (L⁻¹ • x)
  inner := fun x => u.inner (L⁻¹ • x)
  outer := fun x => u.outer (L⁻¹ • x)
  S := fun x => u.S (L⁻¹ • x)

theorem source_law (h : 0 < L) (d : Valid (w/L) R 1 a b M u) (x : Space) :
    let physical := (u.dilate L).sources w a b
    let reference := u.sources (w/L) a b
    physical.mass x = reference.mass (L⁻¹ • x) ∧
    physical.pressure x = reference.pressure (L⁻¹ • x) ∧
    physical.current x = L⁻¹ • reference.current (L⁻¹ • x) ∧
    physical.stress x = reference.stress (L⁻¹ • x) := by
  have t := d.rolling.openSet.measurableSet
  have i := fraction_expand h (w/L) t x
  have j := trial_expand h (w/L) a b u.inner u.outer d.measurable t x
  have k := current_expand h (w/L) u.μ d.sheet.measurable x
  rw [mul_div_cancel₀ _ h.ne'] at i j k
  exact ⟨i,j,k,rfl⟩

theorem Valid.dilate (h : 0 < L) (d : Valid (w/L) R 1 a b M u) :
    Valid w (L*R) L a b M (u.dilate L) := by
  have s := d.sheet.dilate h
  rw [mul_div_cancel₀ _ h.ne'] at s
  have c : ContDiff ℝ ∞ (fun x : Space => L⁻¹ • x) := by fun_prop
  refine ⟨d.rolling.expand h,preimage_mono d.inside,
    d.measurable.preimage c.continuous.measurable,
    ⟨d.inner.continuous.comp c.continuous,fun _ => d.inner.range _⟩,
    ⟨d.outer.continuous.comp c.continuous,fun _ => d.outer.range _⟩,s,
    fun v => (d.smooth v).comp c,fun _ => d.symmetric _,?_⟩
  intro x v
  have j : (u.dilate L).pressure w a b x = u.pressure (w/L) a b (L⁻¹ • x) :=
    (source_law h d x).2.1
  rw [j]
  simpa only [Input.dilate,div_one] using d.stress (L⁻¹ • x) v

theorem placements (h : 0 < L) (j : ∀ᵐ y ∂u.μ, y ∈ frontier u.I ∪ frontier u.O) :
    ∀ᵐ y ∂(u.dilate L).μ, y ∈ frontier (u.dilate L).I ∪ frontier (u.dilate L).O := by
  apply surface_ae (p:=fun y => y ∈ frontier (expand L u.I) ∪ frontier (expand L u.O))
    (isClosed_frontier.union isClosed_frontier).measurableSet
  rw [expand_frontier h,expand_frontier h]
  simpa only [mem_union,expand_mem h] using j

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

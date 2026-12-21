/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularModeExpand
public import PlasmaLean.Design.CircularModeMean
public import PlasmaLean.Design.CircularModeReal

/-! # Analytic solution of the two-angle cohomological equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

def primitive (ω : ℝ) (f : Angles → ℂ) := series (invert ω (coeff2 f))

/-- On losing σ of strip width, division costs five powers of σ
for the primitive and six for its full complex derivative. -/
theorem cohomology {ω γ s σ A : ℝ} {f : Angles → ℂ}
    (hp : 0 < γ) (hg : γ ≤ 1) (hw : ω ∈ retained γ 3)
    (ha : 0 ≤ A) (h : StripFunction s A f) (zero : coeff2 f 0 = 0)
    (hs : 0 < σ) (hu : σ ≤ 1) (lt : σ < s) :
    let v := primitive ω f
    StripFunction (s-σ) (55296*(A/γ)/σ^5) v ∧ coeff2 v 0 = 0 ∧
      ((∀ x y : ℝ, (f (x,y)).im = 0) → ∀ x y : ℝ, (v (x,y)).im = 0) ∧
      ∀ z ∈ strip (s-σ), fderiv ℂ v z ((ω:ℂ),1) = f z ∧
        ‖fderiv ℂ v z‖ ≤ 884736*(A/γ)/σ^6 := by
  have half := half_pos hs
  have us : σ/2 ≤ 1 := by linarith
  have rs : s-σ/2 < s := by linarith
  have sr : σ/2 < s-σ/2 := by linarith
  have dec := h.decay (half.trans sr) rs
  obtain ⟨funct,eq⟩ := inverse_series hp hg hw ha dec zero half us
  have ex := h.expand ha rs half us sr
  rw [show s-σ/2-σ/2 = s-σ by ring] at funct eq ex
  refine ⟨?_,?_,fun re => inverse_real re ω,?_⟩
  · rw [show 55296*(A/γ)/σ^5 = 1728*(A/γ)/(σ/2)^5 by ring]
    exact funct
  · have summ := StripFunction.summable_of_decay (div_nonneg ha hp.le)
      (invert_decay hp hg hw ha dec) half us sr
    rw [primitive,series_mean summ]
    simp [invert,zero]
  · intro z hz
    rw [show 884736*(A/γ)/σ^6 = 13824*(A/γ)/(σ/2)^6 by ring]
    exact ⟨(eq z hz).1.trans (ex z hz),(eq z hz).2⟩

end PlasmaLean.Circular.CoilControl.Newton

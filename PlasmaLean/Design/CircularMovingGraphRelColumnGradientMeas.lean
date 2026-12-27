/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnGradientProduct

/-! # Gradient estimates for product smoothing -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Variation
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species
open Multiplier

local instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

variable {U : ℝ → Y → ℝ} {a h ε : ℝ} {v : ℝ → ℝ}

theorem productGrad_meas (m : Measurable (Function.uncurry U))
    (l : ∀ t, LocallyIntegrable (U t) volume) (q : 0 < a) (p : 0 < h) :
    StronglyMeasurable (Function.uncurry (fun t => productGrad a h (U t))) := by
  let k := rectangle a h
  let f (y : ℝ × Y) (x : Y) := U y.1 x • fderiv ℝ k (y.2-x)
  have b : Measurable (Function.uncurry f) := by
    have d := ((rectangle_smooth a h).continuous_fderiv (by simp)).measurable
    have j : Measurable (fun x : (ℝ × Y) × Y => U x.1.1 x.2) :=
      m.comp (measurable_fst.fst.prodMk measurable_snd)
    unfold Function.uncurry f k
    fun_prop
  have e : (fun y : ℝ × Y => fderiv ℝ (sweep (U y.1) k) y.2) =
      (fun y => ∫ x, f y x) := by
    funext y
    exact ((rectangle_compact q p).hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (l y.1) ((rectangle_smooth a h).of_le (by simp)) y.2).fderiv
  have i : StronglyMeasurable (fun y : ℝ × Y => fderiv ℝ (sweep (U y.1) k) y.2) := by
    rw [e]
    exact b.stronglyMeasurable.integral_prod_right' (ν:=volume)
  exact (show Continuous (fun w : Y →L[ℝ] ℝ => w.comp (ContinuousLinearMap.inr ℝ ℝ Space))
    by fun_prop).comp_stronglyMeasurable i

theorem momentumGrad_meas (m : Measurable (Function.uncurry U))
    {M L : ℝ} (u : ∀ t, Slot L M (U t)) (n : ∀ t x, 0 ≤ U t x) (p : 0 < h) :
    StronglyMeasurable (Function.uncurry (fun t => momentumGrad h (U t))) := by
  let f (y : ℝ × Y) (x : Space) := (U y.1 (y.2.1,x)-U y.1 y.2) • fderiv ℝ (bump h) (y.2.2-x)
  have b : Measurable (Function.uncurry f) := by
    have := ((bump_smooth h (X:=Space)).continuous_fderiv (by simp)).measurable
    have i : Measurable (fun z : (ℝ × Y) × Space => U z.1.1 (z.1.2.1,z.2)) :=
      m.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))
    have j : Measurable (fun z : (ℝ × Y) × Space => U z.1.1 z.1.2) := m.comp measurable_fst
    unfold Function.uncurry f
    fun_prop
  refine Eq.mp (congrArg StronglyMeasurable ?_) (b.stronglyMeasurable.integral_prod_right' (ν:=volume))
  funext y
  obtain ⟨_,b⟩ := (u y.1).fuel (n y.1) y.2.1
  exact (b.smear_derivative p y.2.2).symm

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Variation

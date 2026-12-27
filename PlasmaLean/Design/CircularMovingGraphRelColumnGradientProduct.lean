/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCombineTranslations
public import PlasmaLean.Design.CircularMovingGraphRelColumnChainGradient

/-! # Gradient estimates for product smoothing -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Variation
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species
open Multiplier

variable {L M h a : ℝ} {F : Y → ℝ}

def productGrad (a h : ℝ) (F : Y → ℝ) (x : Y) : Space →L[ℝ] ℝ :=
  (fderiv ℝ (sweep F (rectangle a h)) x).comp (ContinuousLinearMap.inr ℝ ℝ Space)

theorem momentum_apply (f : Slot L M F) (n : ∀ y, 0 ≤ F y)
    (p : 0 < h) (x : Y) (v : Space) :
    momentumGrad h F x v = ∫ u, F (x.1,u) * fderiv ℝ (bump h) (x.2-u) v := by
  obtain ⟨_,b⟩ := f.fuel n x.1
  let A : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have d := (bump_compact p).hasFDerivAt_convolution_right A b.finite.locallyIntegrable
    ((bump_smooth h).of_le (by simp)) x.2
  change fderiv ℝ (convolution (fun u => F (x.1,u)) (bump h) A volume) x.2 v = _
  rw [d.fderiv,convolution_precompR_apply A b.finite.locallyIntegrable
    ((bump_compact p).fderiv ℝ) ((bump_smooth h).continuous_fderiv (by simp))]
  rfl

theorem product_apply (f : Slot L M F) (n : ∀ y, 0 ≤ F y) (l : LocallyIntegrable F volume)
    (q : 0 < a) (p : 0 < h) (x : Y) (v : Space) :
    productGrad a h F x v = ∫ u, bump a u * momentumGrad h F (x.1-u,x.2) v := by
  change fderiv ℝ (sweep F (rectangle a h)) x (0,v) = _
  have j := sweep_first_int l (rectangle_smooth _ _) (rectangle_compact q p) x (0,v)
  rw [sweep_deriv l (rectangle_smooth _ _) (rectangle_compact q p)]
  change (∫ y, F y * fderiv ℝ (rectangle a h) (x-y) (0,v) ∂(volume : Measure ℝ).prod volume) = _
  rw [integral_prod _ j]
  rw [← integral_sub_left_eq_self (fun u => bump a u * momentumGrad h F (x.1-u,x.2) v) volume x.1]
  simp only [rectangle_deriv,Prod.fst_sub,Prod.snd_sub,mul_zero,zero_mul,zero_add,
    sub_sub_cancel,momentum_apply f n p,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  apply integral_congr_ae
  filter_upwards with y
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Variation

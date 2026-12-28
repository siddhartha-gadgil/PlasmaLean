/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceComparison

/-! # Sensitivity of the backward density to terminal variance -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat.Signed

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


open Bath
variable {m γ T : ℝ} {p X q : Space}

theorem second_small (pu : 0 < u) (x : ℝ) : |second u x| ≤ 1/(u*√u) := by
  have p := sqrt_pos_of_pos pu
  rw [second,abs_mul,abs_div,abs_of_pos (by positivity : 0 < 4*u^2),
    abs_of_pos (bell_pos pu _)]
  have d : |x^2-2*u| ≤ x^2+4*u := by
    rw [abs_le]
    constructor <;> nlinarith
  apply le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right d (by positivity)) (bell_pos pu x).le)
  rw [bell,neg_div,exp_neg]
  calc
    _ = (x^2/(4*u)+1) / exp (x^2/(4*u)) * (1/(u*√u)) := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity)
      ((div_le_one (exp_pos _)).mpr (add_one_le_exp _))

theorem width_change (p : 0 < u) (b c x : ℝ) :
    |bell (b^2+u) x - bell (c^2+u) x| ≤ 1/(u*√u) * |b^2-c^2| := by
  rw [←Real.norm_eq_abs,←Real.norm_eq_abs]
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun y => bell (y+u) x) (f':=fun y => second (y+u) x) ?_ ?_
    (convex_Ici (0:ℝ)) (sq_nonneg c) (sq_nonneg b)
  · intro y hy
    have h : 0 < y+u := add_pos_of_nonneg_of_pos hy p
    have k := bell_deriv ((hasDerivAt_id' y).add_const u) (hasDerivAt_const y x) h
    simpa using k.hasDerivWithinAt (s:=Ici 0)
  intro y hy
  have q : u ≤ y+u := le_add_of_nonneg_left hy
  rw [Real.norm_eq_abs]
  exact (second_small (p.trans_le q) x).trans
    (one_div_le_one_div_of_le (by positivity) (mul_le_mul q (sqrt_le_sqrt q)
      (sqrt_nonneg _) (p.le.trans q)))

variable (σ : Detector a R)

theorem probe_width (pm : 0 < m) (pg : 0 < γ) (ps : 0 < s) (D : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ {t T : ℝ}, T-t = s → ∀ (b c z : ℝ) (x p : Space),
      p ∈ closedBall (0:Space) D →
      |probe σ T b z m γ (t,x,p) - probe σ T c z m γ (t,x,p)| ≤ C * |b^2-c^2| := by
  let u := fun p => cubic s * spread σ.pa m γ p
  have low (p : Space) : 0 < u p := by
    unfold u
    rw [cubic_eq ps.le]
    exact mul_pos (pow_pos ps _) (spread_pos σ.pa pm pg _)
  have j : Continuous u := continuous_const.mul (spread_smooth σ.pa pm γ).continuous
  have l : Continuous (fun p => 1/(u p*√(u p))) :=
    continuous_const.div (j.mul j.sqrt) (fun p => (mul_pos (low p) (sqrt_pos_of_pos (low p))).ne')
  obtain ⟨K,k⟩ := (isCompact_closedBall (0:Space) D).exists_bound_of_continuousOn l.continuousOn
  refine ⟨|K|,abs_nonneg _,?_⟩
  intro t T h b c z x p hp
  unfold probe packet profile variance
  rw [←mul_sub,←mul_sub,←mul_sub,abs_mul,abs_mul,abs_mul,h]
  have d : |Spatial.clock t| ≤ 1 := by
    rw [abs_of_nonneg Spatial.clock.nonneg]
    exact Spatial.clock.le_one
  apply le_trans (mul_le_of_le_one_left (by positivity) d)
  apply le_trans (mul_le_of_le_one_left (by positivity) (σ.lx _))
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (σ.lp _))
  exact (width_change (low p) b c _).trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans ((k p hp).trans (le_abs_self K))) (abs_nonneg _))


end Conduction.Transit.Heat.Signed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

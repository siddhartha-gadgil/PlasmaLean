/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCausalBase

/-! # Causal time smoothing of traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped Convolution
open scoped RealInnerProductSpace ContDiff

variable {T x κ t : ℝ} {f D : ℝ → ℝ}

theorem smooth_split (i : IntegrableOn f (Ioc 0 T)) (p : 0 < κ) (x : ℝ) (ht : t ≤ T) :
    smooth T x f κ t = smooth T 0 (fun s => f s-x) κ t + x := by
  have b := ((center_smooth κ (t-κ)).continuous.integrable_of_hasCompactSupport
    (center_compact p (t-κ)) (μ:=volume))
  have j : IntegrableOn (fun s => f s-x) (Ioc 0 T) :=
    i.sub (integrableOn_const measure_Ioc_lt_top.ne)
  have a : Integrable (fun s => extend T 0 (fun s => f s-x) s * atCenter κ (t-κ) s) :=
    (bump_compact p).convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (extend_local j 0) (bump_smooth κ).continuous (t-κ)
  have e : (fun s => extend T x f s * atCenter κ (t-κ) s) =
      fun s => extend T 0 (fun s => f s-x) s * atCenter κ (t-κ) s + x*atCenter κ (t-κ) s := by
    funext s
    by_cases r : s ≤ T
    · simp only [extend,ite_eq_left r]
      split <;> ring
    rw [atCenter,bump_off p (show κ ≤ ‖t-κ-s‖ by
      rw [Real.norm_eq_abs]; linarith [neg_le_abs (t-κ-s)])]
    ring
  unfold smooth
  rw [e,integral_add a (b.const_mul x),integral_const_mul]
  simp only [atCenter,integral_sub_left_eq_self,bump_integral p,mul_one]

theorem deriv_split (i : IntegrableOn f (Ioc 0 T)) (p : 0 < κ) (x : ℝ) (ht : t ≤ T) :
    deriv (smooth T x f κ) t = deriv (smooth T 0 (fun s => f s-x) κ) t := by
  have j : IntegrableOn (fun s => f s-x) (Ioc 0 T) :=
    i.sub (integrableOn_const measure_Ioc_lt_top.ne)
  have a := ((regular i p x).differentiable (by simp) t).hasDerivAt
  have b := ((regular j p 0).differentiable (by simp) t).hasDerivAt.add_const x
  have d : HasDerivWithinAt (smooth T x f κ) _ (Iic t) t :=
    b.hasDerivWithinAt.congr (fun _ h => smooth_split i p x (le_trans h ht))
      (smooth_split i p x ht)
  exact ((a.hasDerivWithinAt (s:=Iic t)).derivWithin (uniqueDiffWithinAt_Iic t)).symm.trans
    (d.derivWithin (uniqueDiffWithinAt_Iic t))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal

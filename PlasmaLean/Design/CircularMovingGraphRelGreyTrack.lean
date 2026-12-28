/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGreyRay

/-! # A comparison estimate for a moving source function on a ray -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Grey


variable {a j S S' w w' : ℝ → ℝ} {t R : ℝ}

/-- Integrating factor comparison on the closed pulse interval. -/
theorem barrier (ha : Continuous a) (init : w 0 ≤ 0)
    (dw : ∀ t ∈ Icc (0:ℝ) 10, HasDerivAt w (w' t) t)
    (weak : ∀ t ∈ Icc (0:ℝ) 10, w' t + a t*w t ≤ 0) (ht : t ∈ Icc (0:ℝ) 10) :
    w t ≤ 0 := by
  let F (t : ℝ) := Real.exp (depth a t)*w t
  let G (t : ℝ) := Real.exp (depth a t)*(w' t + a t*w t)
  have d : ∀ t ∈ Icc (0:ℝ) 10, HasDerivAt F (G t) t := by
    intro s hs
    convert (depth_deriv ha s).exp.mul (dw s hs) using 1
    unfold G
    ring
  have dec : AntitoneOn F (Icc 0 10) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun s hs => (d s hs).continuousAt.continuousWithinAt)
      (fun s hs => (d s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (weak s (interior_subset hs)))
  have neg := (dec (by norm_num : (0:ℝ) ∈ Icc 0 10) ht ht.1).trans
    (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (depth a 0)).le init)
  exact nonpos_of_mul_nonpos_right neg (Real.exp_pos _)

/-- If emission equals absorption rate times S, and the source function
changes by at most R per unit optical depth, a matched initial field
stays within R of S even for time-varying absorption. -/
theorem track (ha : Continuous a) (hj : Continuous j) (p : 0 ≤ R)
    (dj : ∀ t ∈ Icc (0:ℝ) 10, j t = a t*S t)
    (ds : ∀ t ∈ Icc (0:ℝ) 10, HasDerivAt S (S' t) t)
    (slow : ∀ t ∈ Icc (0:ℝ) 10, |S' t| ≤ a t*R) (ht : t ∈ Icc (0:ℝ) 10) :
    |along a j (S 0) t - S t| ≤ R := by
  let I := along a j (S 0)
  have e : I 0 = S 0 := initial _ _ _
  have d (s) : HasDerivAt I (j s - a s*I s) s := equation ha hj _ _
  have u : I t-S t-R ≤ 0 := by
    apply barrier (w:=fun s => I s-S s-R) (w':=fun s => j s-a s*I s-S' s)
      ha (by simp [e,p]) (fun s hs => ((d s).sub (ds s hs)).sub_const _) _ ht
    intro s hs
    linarith only [dj s hs,(abs_le.mp (slow s hs)).1]
  have v : S t-I t-R ≤ 0 := by
    apply barrier (w:=fun s => S s-I s-R) (w':=fun s => S' s-(j s-a s*I s))
      ha (by simp [e,p]) (fun s hs => ((ds s hs).sub (d s)).sub_const _) _ ht
    intro s hs
    linarith only [dj s hs,(abs_le.mp (slow s hs)).2]
  change |I t-S t| ≤ R
  exact abs_le.mpr ⟨by linarith only [v],by linarith only [u]⟩

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

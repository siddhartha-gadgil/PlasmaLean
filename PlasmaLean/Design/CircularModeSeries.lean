/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import PlasmaLean.Design.CircularModeTerm
public import PlasmaLean.Design.CircularModeSolve

/-! # A right inverse on Fourier series with exponential decay -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

variable {a : Mode → ℂ} {A s σ : ℝ} {n : ℕ} {z : Angles}

theorem Decay.sum (h : Decay a A s n) (ha : 0 ≤ A) (hs : 0 < σ) (hu : σ ≤ 1)
    (hz : z ∈ strip (s-σ)) :
    Summable (fun k => a k * wave k z) ∧ ‖series a z‖ ≤ 36*2^n*n.factorial*A/σ^(n+2) :=
  dominated ha hs hu (fun k => (h.term hz k).trans (major_bound ha hs n k))

theorem Decay.diff (h : Decay a A s n) (ha : 0 ≤ A) (hs : 0 < σ) (hu : σ ≤ 1)
    (hz : z ∈ strip (s-σ)) :
    HasFDerivAt (series a) (∑' k, modeD a k z) z := by
  obtain ⟨r,pr,inc⟩ := Metric.isOpen_iff.mp (strip_open _) z hz
  have mem := Metric.mem_ball_self (x := z) pr
  exact hasFDerivAt_tsum_of_isPreconnected (f := fun k y => a k * wave k y)
    (f' := modeD a) (major_sum ha hs hu (n+1)).1 Metric.isOpen_ball
    (convex_ball z r).isPreconnected (fun k y _ => modeD_has a k y)
    (fun k y hy => h.dterm ha hs (inc hy) k) mem (h.sum ha hs hu hz).1 mem

theorem Decay.apply (h : Decay a A s n) (ha : 0 ≤ A) (hs : 0 < σ) (hu : σ ≤ 1)
    (hz : z ∈ strip (s-σ)) (v : Angles) :
    fderiv ℂ (series a) z v = ∑' k, (a k * wave k z) * phaseK k v := by
  rw [(h.diff ha hs hu hz).fderiv]
  have summ := (dominated (f := fun k => modeD a k z) ha hs hu (h.dterm ha hs hz)).1
  exact (ContinuousLinearMap.apply ℂ ℂ v).map_tsum summ

end PlasmaLean.Circular.CoilControl.Newton

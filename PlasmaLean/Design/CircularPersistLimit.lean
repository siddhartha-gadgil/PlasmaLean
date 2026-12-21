/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistJac

/-! # Return derivatives for equations tending to a stationary orbit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {ι : Type*} {l : Filter ι} {T : ℝ}
  {F : ι → ℝ → Plane → Plane} {A J : ℝ → Plane →L[ℝ] Plane}

theorem NearZero.returns (h : NearZero F l T A) (pt : 0 ≤ T)
    (j0 : J 0 = ContinuousLinearMap.id ℝ Plane)
    (dj : ∀ t ∈ Icc (-T) T, HasDerivAt J ((A t).comp (J t)) t)
    {z : ι → Plane} (hz : Tendsto z l (𝓝 0)) :
    ∃ X : ι → Plane → ℝ → Plane,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ᶠ y in 𝓝 (z i), Tracks (X i) (F i) y T ε) ∧
      Tendsto (fun i => X i (z i) T) l (𝓝 0) ∧
      (∀ᶠ i in l, DifferentiableAt ℝ (fun y => X i y T) (z i)) ∧
      Tendsto (fun i => fderiv ℝ (fun y => X i y T) (z i)) l (𝓝 (J T)) := by
  obtain ⟨X,ok⟩ := h.track pt
  have ev (ε) (pe : 0 < ε) : ∀ᶠ i in l, ∀ᶠ y in 𝓝 (z i), Tracks (X i) (F i) y T ε := by
    obtain ⟨δ,pδ,good⟩ := ok ε pe
    filter_upwards [good,hz.eventually (ball_mem_nhds _ pδ)] with i hi zi
    filter_upwards [isOpen_ball.mem_nhds zi] with y hy using hi y (by simpa using hy)
  have tip := right_mem_Icc.mpr (neg_le_self pt)
  have lim : Tendsto (fun i => X i (z i) T) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε pe
    filter_upwards [ev ε pe] with i hi
    simpa using (hi.self_of_nhds.2 T tip).2
  let G := fun i t => fderiv ℝ (F i t) (X i (z i) t)
  have coef : TendstoUniformlyOn G A l (Icc (-T) T) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε pe
    obtain ⟨r,pr,good⟩ := h.close ε pe
    filter_upwards [good,ev r pr] with i hi e t ht
    exact (hi t ht _ (by simpa using (e.self_of_nhds.2 t ht).2.le :
      X i (z i) t ∈ closedBall (0:Plane) r)).2.2
  obtain ⟨r,K,pr,pk,good⟩ := h.bounds
  choose! J' init der df using fun i (hi : LocalBounds (F i) T r K)
    (tr : ∀ᶠ y in 𝓝 (z i), Tracks (X i) (F i) y T (r/2)) => jac pt pr pk hi tr
  have both := good.and (ev _ (half_pos pr))
  refine ⟨X,ev,lim,both.mono (fun i hi => (df i hi.1 hi.2).differentiableAt),?_⟩
  have last := linear_limit (Ji := J') pt h.cont j0 dj
    (both.mono fun i hi => ⟨init i hi.1 hi.2,der i hi.1 hi.2⟩) coef
  exact last.congr' (both.mono fun i hi => (df i hi.1 hi.2).fderiv.symm)

end Persist

end PlasmaLean.Circular.Construction.Flow

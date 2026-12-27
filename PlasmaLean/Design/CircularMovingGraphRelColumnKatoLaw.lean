/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoCost

/-! # Removing the fixed-width errors in the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

open Translate
variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {α η N : ℝ}
    {χ W : ℝ → Y → ℝ} {K : Set Y}

variable {R U A J : ℝ}

theorem law (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (i : Fin 6) (rate : ∀ s, 0 < s → angle i s = α/s^3) (pα : 0 ≤ α)
    (u : 0 < U) (wide : 2*U < R)
    (w : ContDiff ℝ 1 (Function.uncurry W)) (v : ∀ t, SpinFree (W t))
    (zero : ∀ t ∈ Icc 0 T, ∀ x : Y, U ≤ ‖x.2‖ → speciesPhase r i t x = W t x)
    (st : ∀ x : Y, ‖x.2‖ < R → |seedProfile l r₀ Z i x - W 0 x| ≤ A)
    (g : ∀ t ∈ Icc 0 T, ∀ x : Y, ‖x.2‖ < R →
      |slice (Q i) t x - dt W t x - acting W (speciesFlow r i) t x| ≤ J) :
    Front.Kato T R A J i (field r i) (rawD r i W) := by
  rintro φ cp sg ⟨B,op⟩ ρ cm m rad
  have p := cp.of_le (by simp : (1:ℕ∞ω) ≤ ∞)
  have a := cm.of_le (by simp : (1:ℕ∞ω) ≤ ∞)
  have h : 0 < max 1 B := by positivity
  have b : ∀ t ∈ Icc 0 T, ∀ z, max 1 B < |z| → φ (t,z) = 0 :=
    fun t ht z hz => op t ht z (lt_of_le_of_lt (le_max_right _ _) hz)
  obtain ⟨K,k⟩ := cropped_probe (T:=T) h u p a sg m rad
  obtain ⟨ix,x⟩ := test_left r i h u wide p a b k w zero
  refine ⟨ix,?_⟩
  rw [x,add_mul]
  exact (uncut r src i rate pα k w v).trans
    (add_le_add (test_start l r₀ Z i u wide.le p a (b 0 ⟨le_rfl,r.pt.le⟩) sg m k w st)
      (test_right r src i u wide.le p a b sg m k w g))

/-- Spatially homogeneous radial comparator on a fixed capped ball.
No imposed source bound or angular energy hypothesis. -/
theorem exists_law (i : Fin 6) (rate : ∀ s, 0 < s → angle i s = α/s^3) (pα : 0 ≤ α)
    (u : 0 < U) (wide : 2*U < R) (l₁ : L < U)
    {G : ℝ × Space → ℝ} (w : ContDiff ℝ 1 G)
    (v : ∀ t x y, ‖x‖ = ‖y‖ → G (t,x) = G (t,y))
    (zero : ∀ t ∈ Icc 0 T, ∀ p : Space, U ≤ ‖p‖ → G (t,p) = 0) :
    ∃ A J : ℝ, 0 ≤ A ∧ 0 ≤ J ∧ Front.Kato T R A J i (field r i) (rawD r i (reference G)) := by
  obtain ⟨Q,src⟩ := source_rep r.solution.bounds d
  obtain ⟨N,pn,q⟩ := src.bound
  obtain ⟨B,b₁,b₂⟩ := seedProfile_uniform l r₀
  have k := isCompact_Icc (a:=(0:ℝ)) (b:=T) |>.prod (isCompact_closedBall (0:Space) R)
  obtain ⟨C,c⟩ := k.exists_bound_of_continuousOn w.continuous.continuousOn
  obtain ⟨F,f⟩ := k.exists_bound_of_continuousOn (w.continuous_fderiv one_ne_zero).continuousOn
  let D₁ := max 1 (‖charges e i‖ * ((D+drivenEnvelope e M P D T par)+(D+drivenEnvelope e M P D T par)))
  have pd : 0 ≤ D₁ := le_trans zero_le_one (le_max_left _ _)
  refine ⟨|B|+|C|,N+|F| * D₁,by positivity,by positivity,
    law r src i rate pα u wide (reference_one w) (fun t _ => v t) ?_ ?_ ?_⟩
  · intro t ht x hx
    have j : x.2 ∉ closedBall (0:Space) L :=
      fun h => (l₁.trans_le hx).not_ge (mem_closedBall_zero_iff.mp h)
    simp [speciesPhase,slice,density,indicator_of_notMem j,reference,zero t ht _ hx]
  · intro x hx
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add
      ((seedProfile_bound b₁ b₂ Z i x).trans (le_abs_self _))
      ((c (0,x.2) ⟨⟨le_rfl,r.pt.le⟩,mem_closedBall_zero_iff.mpr hx.le⟩).trans (le_abs_self _)))
  intro t ht x hx
  rw [sub_sub,acting,reference_action w,← Real.norm_eq_abs]
  apply (norm_sub_le _ _).trans
  apply add_le_add (q i _ _)
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  have a : ‖speciesFlow r i t x‖ ≤ D₁ :=
    velocity_bound e i (fun z => (signal_bound r t ht z).1) (fun z => (signal_bound r t ht z).2) x
  refine mul_le_mul ((f (t,x.2) ⟨ht,mem_closedBall_zero_iff.mpr hx.le⟩).trans
    (le_abs_self _)) ?_ (norm_nonneg _) (abs_nonneg _)
  rw [Prod.norm_def,norm_one]
  exact max_le (le_max_left _ _) ((norm_snd_le (speciesFlow r i t x)).trans a)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato

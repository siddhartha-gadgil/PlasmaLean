/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildPath
public import TauCeti.Analysis.ODE.Gronwall.Integrable

/-! # Comparison of kinetic trajectories and sensitivity to the gain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : ℝ → ℝ → X →ₗᵢ[ℝ] X} {F : ℝ → X → X}
  {T ρ t s : ℝ} {K : ℝ≥0} {x₀ : X} {f y : ℝ → X}

variable {G : ℝ → X → X} {L : ℝ≥0} {z : ℝ → X} {z₀ : X} {δ : ℝ}

theorem Path.restrict (p : Path F x₀ T y) (h : t ≤ T) : Path F x₀ t y :=
  ⟨p.cont,fun _ u => p.equation _ (Icc_subset_Icc_right h u)⟩

theorem Path.local_bound (b : Gain F K T) (d : Gain G L T)
    (p : Path F x₀ T y) (q : Path G z₀ T z)
    (l : ∀ s ∈ Icc 0 T, dist (F s (z s)) (G s (z s)) ≤ δ)
    (a : 0 ≤ δ) (h : t ∈ Icc 0 T) :
    dist (y t) (z t) ≤ dist x₀ z₀ + T*δ + K * ∫ s in (0:ℝ)..t, dist (y s) (z s) := by
  have c := p.cont.dist q.cont
  have i := (b.along p.cont).intervalIntegrable (μ := volume) 0 t
  have j := (d.along q.cont).intervalIntegrable (μ := volume) 0 t
  have w := (c.intervalIntegrable (μ := volume) 0 t).const_mul (K : ℝ)
  rw [p.equation t h,q.equation t h,ODE.picard_apply,ODE.picard_apply]
  refine (dist_add_add_le _ _ _ _).trans ?_
  rw [add_assoc (dist x₀ z₀)]
  apply add_le_add le_rfl
  rw [dist_eq_norm,← intervalIntegral.integral_sub i j]
  have v : IntervalIntegrable (fun _ => δ) volume 0 t := intervalIntegrable_const
  refine (intervalIntegral.norm_integral_le_of_norm_le h.1 ?_ (v.add w)).trans ?_
  · filter_upwards with r hr
    have hr' : r ∈ Icc 0 T := ⟨hr.1.le,hr.2.trans h.2⟩
    rw [← dist_eq_norm]
    exact (dist_triangle _ (F r (z r)) _).trans ((add_le_add
      ((b.lip r hr').dist_le_mul _ _) (l _ hr')).trans_eq (add_comm _ _))
  rw [intervalIntegral.integral_add v w,intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,sub_zero,smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right h.2 a) le_rfl

theorem Path.compare (b : Gain F K T) (d : Gain G L T)
    (p : Path F x₀ T y) (q : Path G z₀ T z)
    (l : ∀ s ∈ Icc 0 T, dist (F s (z s)) (G s (z s)) ≤ δ)
    (a : 0 ≤ δ) (h : t ∈ Icc 0 T) :
    dist (y t) (z t) ≤ (dist x₀ z₀ + T*δ) * exp (K * t) := by
  have c := (p.cont.dist q.cont).continuousOn.integrableOn_Icc (μ := volume) (a := 0) (b := T)
  have u : ∀ r ∈ Icc 0 T, dist (y r) (z r) ≤
      dist x₀ z₀ + T*δ + K * ∫ s in (0:ℝ)..r, dist (y s) (z s) :=
    fun _ hr => p.local_bound b d q l a hr
  simpa only [sub_zero] using TauCeti.le_mul_exp_of_le_add_mul_integral c K.coe_nonneg
    ((ae_restrict_mem measurableSet_Icc).mono u) h (u _ h)

theorem Path.unique (b : Gain F K T) (p : Path F x₀ T y) (q : Path F x₀ T z) :
    EqOn y z (Icc 0 T) := by
  intro r h
  have k := p.compare b b q (δ := 0) (fun _ _ => (dist_self _).le) le_rfl h
  simpa using k

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildJoint

/-! # Causality and uniform size of prescribed field kinetic solutions -/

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

open MaxwellGroup (Window)
variable {H : Type*} [TopologicalSpace H]
  {V : H → ℝ → ℝ → X →ₗᵢ[ℝ] X} {G : H → ℝ → X → X} {z : H → ℝ → X}

theorem Solves.initial_segment (e : Solves U ρ F x₀ T f) {D : ℝ → ℝ → X →ₗᵢ[ℝ] X}
    {A : ℝ → X → X} (p : t ≤ T) (a : EqOn F A (Icc 0 t))
    (d : ∀ r ∈ Icc 0 t, ∀ s ∈ Icc 0 t, ∀ x, U r s x = D r s x) :
    Solves D ρ A x₀ t f := by
  refine ⟨e.cont,?_⟩
  intro r h
  have k : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl,h.1.trans h.2⟩
  rw [(e.restrict p).equation r h,carried,carried,d 0 k r h]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  have m := uIcc_subset_Icc k h hs
  dsimp only
  rw [carried,carried,d s m r h,a m]

variable [CompleteSpace X]

theorem Solves.causal {D : ℝ → ℝ → X →ₗᵢ[ℝ] X} {A : ℝ → X → X}
    (b : Gain A K T) (g : Streaming D) (e : Solves U ρ F x₀ T f) (q : Solves D ρ A x₀ T y)
    (p : t ∈ Icc 0 T) (a : EqOn F A (Icc 0 t))
    (d : ∀ r ∈ Icc 0 t, ∀ s ∈ Icc 0 t, ∀ x, U r s x = D r s x) :
    f t = y t :=
  Solves.unique (b.restrict p.2) g (e.initial_segment p.2 a d) (q.restrict p.2) ⟨p.1,le_rfl⟩

theorem Solves.size (b : Gain F K T) (g : Streaming U)
    (e : Solves U ρ F x₀ T f) (z : ∀ s ∈ Icc 0 T, F s 0 = 0) (p : t ∈ Icc 0 T) :
    ‖f t‖ ≤ ‖x₀‖ * exp ((K-ρ)*t) := by
  have w : Path (moving U ρ F) 0 T (fun _ => 0) := by
    refine ⟨continuous_const,?_⟩
    intro r h
    rw [ODE.picard_apply,zero_add]
    have m : EqOn (fun s => moving U ρ F s 0) (fun _ => (0:X)) (uIcc 0 r) := by
      intro s hs
      have l := uIcc_subset_Icc (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,h.1.trans h.2⟩) h hs
      change moving U ρ F s 0 = 0
      rw [moving,map_zero,z s l,map_zero]
    rw [intervalIntegral.integral_congr m,intervalIntegral.integral_zero]
  have a := b.moving g ρ
  have n := Path.compare a a (e.path b g) w (δ := 0) (fun _ _ => (dist_self _).le) le_rfl p
  simp only [dist_zero_right,carried,norm_smul,Real.norm_of_nonneg
    (show 0 ≤ WaveZone.survival ρ 0 t from (exp_pos _).le),
    LinearIsometry.norm_map,mul_zero,add_zero] at n
  rw [← mul_le_mul_iff_right₀ (show 0 < WaveZone.survival ρ 0 t from exp_pos _)]
  refine n.trans_eq ?_
  rw [mul_left_comm,WaveZone.survival,← exp_add,sub_zero,sub_mul,add_sub_cancel]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

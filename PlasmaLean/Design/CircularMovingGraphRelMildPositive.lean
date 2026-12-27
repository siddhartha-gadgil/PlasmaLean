/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildExtend

/-! # Positivity and a linear density ceiling independent of the loss shift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open scoped ENNReal

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} {r : ℝ≥0∞} [Fact (1 ≤ r)]
  {u v : Lp ℝ r μ} {M N c : ℝ}

open WaveZone (survival)

variable {T ρ t s : ℝ} {F : ℝ → Lp ℝ r μ → Lp ℝ r μ} {K : ℝ≥0}
  {U : ℝ → ℝ → Lp ℝ r μ →ₗᵢ[ℝ] Lp ℝ r μ} {f : ℝ → Lp ℝ r μ}

def Preserves (U : ℝ → ℝ → Lp ℝ r μ →ₗᵢ[ℝ] Lp ℝ r μ) : Prop :=
  ∀ s t, ∀ b, ∀ x, Box b x → Box b (U s t x)

theorem Preserves.carry (b : Preserves U) (ρ s t : ℝ) (d : Box M u) :
    Box (survival ρ t s * M) (Mild.carry U ρ s t u) :=
  (b s t M u d).smul (show 0 ≤ survival ρ t s from (exp_pos _).le)

theorem bound_identity (ρ t M N : ℝ) :
    survival ρ t 0*M +
      (∫ s in (0:ℝ)..t, survival ρ t s * (ρ*(M+s*N)+N)) = M+t*N := by
  have h := WaveZone.envelope_identity (continuous_const (y := N)) M ρ t 0
  simp only [WaveZone.envelope,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    add_zero] at h
  rw [h]
  ring

theorem Solves.box (e : Solves U ρ F u T f) (g : Streaming U) (d : Preserves U)
    (j : Gain F K T) (a : Box M u)
    (c : ∀ s ∈ Icc 0 T, Box (ρ*(M+s*N)+N) (F s (f s))) (h : t ∈ Icc 0 T) :
    Box (M+t*N) (f t) := by
  have i : Continuous (fun s => carry U ρ s t (F s (f s))) :=
    (g.carry_cont ρ).comp (continuous_id.prodMk (continuous_const.prodMk (j.along e.cont)))
  have l : Continuous (fun s => survival ρ t s * (ρ*(M+s*N)+N)) := by
    unfold survival
    fun_prop
  have q : Box (∫ s in (0:ℝ)..t, survival ρ t s * (ρ*(M+s*N)+N))
      (∫ s in (0:ℝ)..t, carry U ρ s t (F s (f s))) := by
    rw [intervalIntegral.integral_of_le h.1,intervalIntegral.integral_of_le h.1]
    apply integral_box (i.intervalIntegrable 0 t).1 (l.intervalIntegrable 0 t).1
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact d.carry ρ s t (c s ⟨hs.1.le,hs.2.trans h.2⟩)
  rw [e.equation t h,← bound_identity ρ t M N]
  exact (d.carry ρ 0 t a).add q

/-- Clipping was used only to solve the auxiliary equation. -/
theorem Safe.original (b : Safe F K T ρ M N) (p : 0 ≤ T)
    (g : Streaming U) (d : Preserves U) (a : Box M u)
    (e : Solves U ρ (extendGain p M N F) u T f) :
    Solves U ρ F u T f ∧ ∀ t ∈ Icc 0 T, Box (M+t*N) (f t) := by
  have h : ∀ t ∈ Icc 0 T, Box (M+t*N) (f t) :=
    fun _ ht => e.box g d (b.extend p) a (fun _ hs => b.bounded p hs _) ht
  refine ⟨⟨e.cont,?_⟩,h⟩
  intro t ht
  rw [e.equation t ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  have v := uIcc_subset_Icc (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,p⟩) ht hs
  dsimp only
  rw [extend_eq p v,(h s v).fix]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

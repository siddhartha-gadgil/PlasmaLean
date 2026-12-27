/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWaveZoneMild
public import TauCeti.Analysis.ODE.NonlinearCaratheodory.Basic

/-! # Duhamel evolution with a nonlinear gain on a transported Banach space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval

open WaveZone (survival)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : ℝ → ℝ → X →ₗᵢ[ℝ] X} {F : ℝ → X → X}
  {T ρ t s : ℝ} {K : ℝ≥0} {x₀ : X} {f y : ℝ → X}

structure Streaming (U : ℝ → ℝ → X →ₗᵢ[ℝ] X) : Prop where
  unit : ∀ s x, U s s x = x
  chain : ∀ r s t x, U s t (U r s x) = U r t x
  joint : Continuous (fun z : ℝ × ℝ × X => U z.1 z.2.1 z.2.2)

structure Gain (F : ℝ → X → X) (K : ℝ≥0) (T : ℝ) : Prop where
  joint : Continuous (fun z : ℝ × X => F z.1 z.2)
  lip : ∀ t ∈ Icc 0 T, LipschitzWith K (F t)

/-- Removing a spatially constant loss and evolving along flights.
Both time orders are used. -/
def carry (U : ℝ → ℝ → X →ₗᵢ[ℝ] X) (ρ s t : ℝ) : X →L[ℝ] X :=
  survival ρ t s • (U s t).toContinuousLinearMap

theorem carried (ρ s t : ℝ) (x : X) :
    carry U ρ s t x = survival ρ t s • U s t x := rfl

theorem carry_dist (ρ s t : ℝ) (x z : X) :
    dist (carry U ρ s t x) (carry U ρ s t z) = survival ρ t s * dist x z := by
  rw [dist_eq_norm,← map_sub,carried,norm_smul,Real.norm_of_nonneg
    (show 0 ≤ survival ρ t s from (exp_pos _).le),LinearIsometry.norm_map,dist_eq_norm]

theorem decay_chain (ρ r s t : ℝ) :
    survival ρ t s * survival ρ s r = survival ρ t r := by
  rw [survival,survival,survival,← exp_add]
  congr 1
  ring

theorem decay_unit (ρ s : ℝ) : survival ρ s s = 1 := by simp [survival]

theorem Streaming.carry_unit (b : Streaming U) (ρ s : ℝ) (x : X) :
    carry U ρ s s x = x := by rw [carried,decay_unit,one_smul,b.unit]

theorem Streaming.carry_chain (b : Streaming U) (ρ r s t : ℝ) (x : X) :
    carry U ρ s t (carry U ρ r s x) = carry U ρ r t x := by
  rw [carried,carried,carried,map_smul,smul_smul,b.chain,decay_chain]

theorem Streaming.carry_cont (b : Streaming U) (ρ : ℝ) :
    Continuous (fun z : ℝ × ℝ × X => carry U ρ z.1 z.2.1 z.2.2) :=
  (show Continuous (fun z : ℝ × ℝ × X => survival ρ z.2.1 z.1) by
    unfold survival; fun_prop).smul b.joint

def moving (U : ℝ → ℝ → X →ₗᵢ[ℝ] X) (ρ : ℝ) (F : ℝ → X → X) (t : ℝ) (x : X) :=
  carry U ρ t 0 (F t (carry U ρ 0 t x))

/-- The opposite exponential factors cancel in the Lipschitz estimate.
Thus conjugation does not enlarge the gain constant. -/
theorem Gain.moving (b : Gain F K T) (g : Streaming U) (ρ : ℝ) :
    Gain (moving U ρ F) K T := by
  constructor
  · exact (g.carry_cont ρ).comp (continuous_fst.prodMk (continuous_const.prodMk
      (b.joint.comp (continuous_fst.prodMk ((g.carry_cont ρ).comp
        (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))))))
  intro t h
  apply LipschitzWith.of_dist_le_mul
  intro x z
  unfold Mild.moving
  rw [carry_dist]
  refine (mul_le_mul_of_nonneg_left ((b.lip t h).dist_le_mul _ _) (show 0 ≤ survival ρ 0 t from (exp_pos _).le)).trans_eq ?_
  rw [carry_dist,← mul_assoc,mul_comm (survival _ _ _) (K : ℝ),
    mul_assoc,← mul_assoc (survival _ _ _),decay_chain,decay_unit,one_mul]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

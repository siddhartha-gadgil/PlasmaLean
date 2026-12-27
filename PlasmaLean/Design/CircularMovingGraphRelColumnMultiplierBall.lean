/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierGap
public import PlasmaLean.Design.CircularMovingGraphRelColumnStripKernel

/-! # A common ball majorant for transport at both points -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Multiplier

open Absorption
open Change.Harmonic

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {i : Fin 6} {α η P₀ Z₀ A C : ℝ} {v ψ : ℝ → ℝ}
    {G : (ℝ × ℝ) × Space → ℝ}

open FrontPair

local instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

theorem ball_density (p : 0 < η) {s : Y} (h : ‖s‖ < η) :
    volume.real (ball (0:Y) 1) * J η s = 1 / η^4 := by
  have d : Module.finrank ℝ Y = 4 := by simp [Y,Space,Module.finrank_prod]
  have b : 0 < volume.real (ball (0:Y) 1) := ENNReal.toReal_pos
    (measure_ball_pos volume (0:Y) one_pos).ne' measure_ball_lt_top.ne
  rw [J,indicator_of_mem (mem_ball_zero_iff.mpr h),Measure.addHaar_real_ball _ _ p.le,d]
  field_simp

theorem ball_control :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ η : ℝ, 0 < η → ∀ s : Y, rectangle η η s ≤ B * J η s := by
  obtain ⟨A,a,x⟩ := bump_bounds (X:=ℝ)
  obtain ⟨C,c,y⟩ := bump_bounds (X:=Space)
  have m : 0 ≤ A*C*volume.real (ball (0:Y) 1) := by positivity
  refine ⟨_,m,fun η p s => ?_⟩
  rcases lt_or_ge ‖s‖ η with h | h
  · rw [mul_assoc (A*C),ball_density p h]
    have u := (x η p s.1).1
    have v := (y η p s.2).1
    simp only [Module.finrank_self,pow_one,Space,finrank_euclideanSpace_fin] at u v
    exact (mul_le_mul u v (bump_nonneg p _) (by positivity)).trans_eq (by ring)
  exact (productKernel_off p h).le.trans (mul_nonneg m (J_pos _ _))

theorem derivative_off (p : 0 < η) {s : Y} (h : η ≤ ‖s‖) :
    fderiv ℝ (rectangle η η) s = 0 := by
  have l : IsLocalMin (rectangle η η) s :=
    Eventually.of_forall fun x => (productKernel_off p h).le.trans (rectangle_nonneg p p x)
  exact l.fderiv_eq_zero

theorem ball_flow (i : Fin 6) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ x : Y × Y, ‖x.1.2‖ ≤ R →
      |flowChange η (speciesFlow r i t) x| ≤
        C * J η (x.2-x.1) * (1 + strip η (t,x.1.1) / η) := by
  obtain ⟨B,b,u⟩ := Translate.fixed_bound one_pos
  obtain ⟨F,f,v⟩ := transport_gap r i R
  have m : 0 ≤ B*F*volume.real (ball (0:Y) 1) := by positivity
  refine ⟨_,m,fun t ht η p q x h => ?_⟩
  unfold flowChange
  rcases lt_or_ge ‖x.2-x.1‖ η with l|l
  · have k := u η p (x.2-x.1) (speciesFlow r i t x.2-speciesFlow r i t x.1)
    rw [one_mul] at k
    rw [mul_assoc (B*F),ball_density p l]
    refine k.trans ((mul_le_mul_of_nonneg_left (v t ht η q x h l.le)
      (show 0 ≤ B / η^5 by positivity)).trans_eq ?_)
    field_simp
  rw [derivative_off p l]
  change |(0:ℝ)| ≤ _
  rw [abs_zero]
  have := strip_nonneg η (t,x.1.1)
  exact mul_nonneg (mul_nonneg m (J_pos _ _)) (by positivity)

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

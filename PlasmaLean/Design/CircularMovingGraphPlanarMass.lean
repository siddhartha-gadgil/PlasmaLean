/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarLine
public import PlasmaLean.Design.CircularMovingGraphRelCapSample
public import PlasmaLean.Design.CircularMovingGraphRelRetardedSplit

/-! # The cap-independent null current estimate for the six physical species -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Bath.Burn.Rel Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species
open Bath.Burn.Rel.Kernel.Local.Reaction
open Bath.Burn.Rel.Mild
open Average (V)
open Metric
open scoped ENNReal
namespace Kinetic

/-- In the physical keV convention even the electron rest energy exceeds 1. -/
theorem rest_floor (i : Fin 6) : 1 ≤ masses i := by
  obtain ⟨d,t,_,a,n⟩ := Collision.masses
  fin_cases i <;> simp [masses] <;> linarith [a.1,n.1,mass_bounds.1]

/-- The angular amplification at the relativistic velocity equals the
momentum divided by rest mass, including at zero. -/
theorem aberration {m : ℝ} (p : 0 < m) (y : Space) :
    ‖V m y‖ / √(1-‖V m y‖^2) = ‖y‖ / m := by
  have h : 0 < Collision.H m y := by unfold Collision.H; positivity
  have hh : Collision.H m y ^ 2 = m^2 + ‖y‖^2 := Real.sq_sqrt (by positivity)
  have v : ‖V m y‖ = ‖y‖ / Collision.H m y := by
    rw [Average.V,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h.le),div_eq_inv_mul]
  have k : 1-‖V m y‖^2 = (m / Collision.H m y)^2 := by
    rw [v,div_pow,div_pow]
    field_simp
    linarith
  rw [k,Real.sqrt_sq (div_nonneg p.le h.le),v]
  field_simp

theorem amplification (i : Fin 6) (y : Space) :
    ‖V (masses i) y‖ / √(1-‖V (masses i) y‖^2) ≤ 1+shellK (masses i) y := by
  rw [aberration (masses_pos i),div_le_iff₀ (masses_pos i)]
  have h : ‖y‖ ≤ √((masses i)^2 + ‖y‖^2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have b : ‖y‖ ≤ masses i + shellK (masses i) y := by unfold shellK; linarith
  nlinarith [mul_nonneg (shellK_nonneg (masses i) y) (sub_nonneg.mpr (rest_floor i))]

def velocity (y : Species.Momentum) := V (masses y.1) y.2
def cost (y : Species.Momentum) := shellK (masses y.1) y.2

theorem kinetic_rate (e : ℝ) (y : Species.Momentum) :
    |charges e y.1| * (‖velocity y‖ / √(1-‖velocity y‖^2)) ≤
      ‖charges e‖ * (1+cost y) := by
  refine (mul_le_mul_of_nonneg_left (amplification y.1 y.2) (abs_nonneg _)).trans ?_
  rw [← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm _ _)
    (add_nonneg zero_le_one (shellK_nonneg _ _))

theorem charge_rate (e : ℝ) (y : Species.Momentum) :
    |charges e y.1| ≤ ‖charges e‖ * (1+cost y) := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans (le_mul_of_one_le_right (norm_nonneg _)
    (le_add_of_nonneg_right (shellK_nonneg _ _)))

theorem velocity_cont : Continuous velocity := by
  rw [continuous_iff_continuousAt]
  intro y
  have h := (Average.continuous_V (masses_pos y.1)).comp continuous_snd (X:=Species.Momentum)
  exact h.continuousAt.congr ((continuous_fst (X:=Fin 6) (Y:=Space)).continuousAt.eventually
    (isOpen_discrete {y.1} |>.mem_nhds rfl) |>.mono
    fun z e => by simp only [velocity,Function.comp_apply,show z.1 = y.1 from e])

theorem cost_cont : Continuous cost := by
  rw [continuous_iff_continuousAt]
  intro y
  have h := (shellK_smooth (masses_pos y.1)).continuous.comp continuous_snd (X:=Species.Momentum)
  exact h.continuousAt.congr ((continuous_fst (X:=Fin 6) (Y:=Space)).continuousAt.eventually
    (isOpen_discrete {y.1} |>.mem_nhds rfl) |>.mono
    fun z e => by simp only [cost,Function.comp_apply,show z.1 = y.1 from e])

end Kinetic
end PlasmaLean.Circular.Construction.Flow.Persist.Planar

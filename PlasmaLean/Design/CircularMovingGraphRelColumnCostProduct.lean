/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCost

/-! # Product majorants for translated column tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal

namespace Column

variable {C L : ℝ} {f : Total}

/-- The endpoint, force and angular tests use one common majorant. -/
def envelope (L : ℝ) (p : Space) :=
  (ball (0:Space) (L+1)).indicator (fun x => 1 + 1 / ‖x‖^2) p

def capacity (L : ℝ) := ∫ y : Species.Momentum, envelope L y.2 ∂Species.μ

theorem envelope_int (L : ℝ) : Integrable (fun y : Species.Momentum => envelope L y.2) Species.μ := by
  have i : IntegrableOn (fun _ : Space => (1:ℝ)) (ball 0 (L+1)) :=
    integrableOn_const measure_ball_lt_top.ne
  exact ((i.add (AngleTest.majorant (L+1) 1)).integrable_indicator measurableSet_ball).comp_snd
    Measure.count

theorem envelope_nonneg (L : ℝ) (p : Space) : 0 ≤ envelope L p :=
  indicator_nonneg (fun _ _ => by positivity) p

theorem capacity_nonneg (L : ℝ) : 0 ≤ capacity L :=
  integral_nonneg fun _ => envelope_nonneg _ _

/-- Uniform majorization after translation of the spatial test. The
distribution may be signed, as happens after subtracting the collision shift. -/
theorem product_cost {χ : Space → ℝ} (i : Integrable χ) (v : Space)
    (b : ∀ᵐ z ∂Species.ν, ‖f z‖ ≤ C)
    (off : ∀ᵐ z ∂Species.ν, z.2.2 ∉ closedBall 0 L → f z = 0)
    {A : ℝ} (pa : 0 ≤ A) {g : Phase → ℝ}
    (e : ∀ z : Phase, z.2.2 ∈ closedBall 0 L → z.2.2 ≠ 0 →
      ‖g z‖ ≤ |χ (z.1-v)| * (A * (1 + 1 / ‖z.2.2‖^2))) :
    |∫ z, f z * g z ∂Species.ν| ≤ (|C| * A * capacity L) * ∫ x, |χ x| := by
  have k := ((i.abs.comp_sub_right v).mul_prod (envelope_int L)).const_mul (|C| * A)
  have np : ∀ᵐ z ∂Species.ν, z.2.2 ≠ 0 := by
    have a : ∀ᵐ x : Space ∂volume, x ≠ 0 := by simp [ae_iff]
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae a)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le k ?_).trans ?_
  · filter_upwards [b,off,np] with z bz hz nz
    by_cases l : z.2.2 ∈ closedBall (0:Space) L
    · have u : z.2.2 ∈ ball (0:Space) (L+1) := closedBall_subset_ball (lt_add_one L) l
      rw [norm_mul]
      refine (mul_le_mul (bz.trans (le_abs_self C)) (e z l nz) (norm_nonneg _) (abs_nonneg _)).trans ?_
      simp only [envelope,indicator_of_mem u]
      exact le_of_eq (by ring)
    rw [hz l,zero_mul,norm_zero]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) pa)
      (mul_nonneg (abs_nonneg _) (envelope_nonneg _ _))
  rw [integral_const_mul,integral_prod_mul (fun x => |χ (x-v)|)
    (fun y : Species.Momentum => envelope L y.2),integral_sub_right_eq_self (fun x => |χ x|)]
  exact le_of_eq (by unfold capacity; ring)

theorem smooth_cost {χ : Space → ℝ} (i : Integrable χ) (v : Space)
    (b : ∀ᵐ z ∂Species.ν, ‖f z‖ ≤ C)
    (off : ∀ᵐ z ∂Species.ν, z.2.2 ∉ closedBall 0 L → f z = 0)
    {A : ℝ} (pa : 0 ≤ A) {g : Phase → ℝ}
    (e : ∀ z : Phase, z.2.2 ∈ closedBall 0 L → ‖g z‖ ≤ |χ (z.1-v)| * A) :
    |∫ z, f z * g z ∂Species.ν| ≤ (|C| * A * capacity L) * ∫ x, |χ x| := by
  refine product_cost i v b off pa fun z l _ => (e z l).trans ?_
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right pa
    (le_add_of_nonneg_right (by positivity))) (abs_nonneg _)

theorem test_box (b : Box C f) : ∀ᵐ z ∂Species.ν, ‖f z‖ ≤ C := by
  filter_upwards [b] with z h
  exact (Real.norm_of_nonneg h.1).trans_le h.2

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

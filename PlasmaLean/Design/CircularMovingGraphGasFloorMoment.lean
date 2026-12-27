/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphGasLaunchPressure

/-! # Centered kinetic moments for the angular temperature floor -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Fields MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

/-- The centered second moment minus a multiple of the local density. -/
def centerDefect (c : ℝ) (u : Space) (f : Space → ℝ) (v : Space) :=
  (‖v-u‖^2-c)*f v

/-- Local finite mass and energy, with an almost everywhere density cap. -/
structure AngularSlice (F : ℝ) (f : Space → ℝ) : Prop where
  mass : Integrable f
  energy : Integrable (fun v => ‖v‖^2 * f v)
  cap : ∀ᵐ v ∂volume, 0 ≤ f v ∧ f v ≤ F

variable {F b β : ℝ} {f : Space → ℝ}

theorem defect_bound {c : ℝ} (pc : 0 ≤ c) (u v : Space) :
    |‖v-u‖^2-c| ≤ (2+c)*(1+‖u‖^2)*(1+‖v‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v u) 2
  have a : |‖v-u‖^2-c| ≤ 2*(‖v‖^2+‖u‖^2)+c := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (‖v‖-‖u‖)]
  apply a.trans
  have e : 1+‖v‖^2+‖u‖^2 ≤ (1+‖u‖^2)*(1+‖v‖^2) := by
    nlinarith [mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖u‖)]
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left e (show 0 ≤ 2+c by positivity))
  nlinarith [mul_nonneg pc (sq_nonneg ‖v‖),mul_nonneg pc (sq_nonneg ‖u‖)]

theorem AngularSlice.weight (a : AngularSlice F f) :
    Integrable (fun v => (1+‖v‖^2)*f v) := by
  simp only [add_mul,one_mul]
  exact a.mass.add a.energy

theorem AngularSlice.defect (a : AngularSlice F f) {c : ℝ} (pc : 0 ≤ c) (u : Space) :
    Integrable (centerDefect c u f) := by
  refine (a.weight.const_mul ((2+c)*(1+‖u‖^2))).mono'
    ((show Continuous (fun v => ‖v-u‖^2-c) by fun_prop).aestronglyMeasurable.mul
      a.mass.aestronglyMeasurable) ?_
  filter_upwards [a.cap] with v hv
  simp only [centerDefect,Real.norm_eq_abs,abs_mul,abs_of_nonneg hv.1,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (defect_bound pc u v) hv.1

theorem gasMax_defect (p : 0 < β) (b c : ℝ) (u : Space) :
    (∫ v, centerDefect c u (fun v => b * gasMax β v) v) =
      b*(3/(2*β)-c+‖u‖^2) := by
  have ev := cellGas_momentum (T:=1/2) (m:=β) (by norm_num) p (fun _ => b) 0
  norm_num [cellGas] at ev
  have e (v : Space) : centerDefect c u (fun v => b * gasMax β v) v =
      b*(‖v‖^2*gasMax β v) - 2*⟪u,(b*gasMax β v) • v⟫ +
      ((‖u‖^2-c)*b)*gasMax β v := by
    rw [centerDefect,norm_sub_sq_real,real_inner_smul_right,real_inner_comm v u]
    ring
  simp_rw [e]
  have i := (gasMax_second p).const_mul b
  have j := (ev.1.const_inner (𝕜:=ℝ) u).const_mul (2:ℝ)
  rw [integral_add _ ((gasMax_int p).const_mul _),integral_sub i j,
    integral_const_mul,integral_const_mul,integral_const_mul,integral_inner ev.1,
    ev.2,inner_zero_right,gasMax_energy p,gasMax_mass p]
  · ring
  · exact i.sub j

end PlasmaLean.Circular.Construction.Flow.Persist.Bath

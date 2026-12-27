/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyFinal
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeight

/-! # The angular cost at the second momentum in the two-point estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Energy

open Change.Harmonic

variable {α η h R ε : ℝ} {W : Y × Y → ℝ} {U χ : Y → ℝ} {u v : ℝ → ℝ}

/-- The gradient is taken at the second momentum, whereas the collision
frequency and extra inverse radius initially refer to the first. -/
def primed (α : ℝ) (W : Y × Y → ℝ) (U : Y → ℝ) (x : Y × Y) :=
  W x * (α / ‖x.1.2‖^3) / ‖x.1.2‖ * ∑ j, rotation j U x.2 ^ 2

def transferFactor := 128 * exp 1

theorem transferFactor_pos : 0 < transferFactor := by
  unfold transferFactor
  positivity

theorem primed_nonneg (p : 0 ≤ α) {x : Y × Y} (m : 0 ≤ W x) :
    0 ≤ primed α W U x := by
  unfold primed
  positivity

/-- Only a bound on the weight and localization of its nonzero set
are used in the comparison. -/
structure SecondWeight (η : ℝ) (χ : Y → ℝ) (v : ℝ → ℝ) (W : Y × Y → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ W x
  bound : ∀ x, W x ≤ 2 * beta x.1.1 * v ‖x.1.2‖ * rectangle η η (x.2 - x.1)
  active : ∀ x, W x ≠ 0 → 2*η < ‖x.1.2‖ ∧ χ x.2 = 1

theorem SecondWeight.floor (n : ∀ x, 0 ≤ W x)
    (b : ∀ x, W x ≤ 2 * beta x.1.1 * rectangle η η (x.2 - x.1))
    (l : ∀ x, W x ≠ 0 → 2*η < ‖x.1.2‖ ∧ χ x.2 = 1) :
    SecondWeight η χ (fun _ => 1) W :=
  ⟨n,fun x => by simpa only [mul_one] using b x,l⟩

theorem SecondWeight.near (a : SecondWeight η χ v W) (p : 0 < η)
    {x : Y × Y} (l : W x ≠ 0) : ‖x.2-x.1‖ < η := by
  by_contra! u
  have z : rectangle η η (x.2-x.1) = 0 := productKernel_off p u
  have j := a.bound x
  rw [z,mul_zero] at j
  exact l (le_antisymm j (a.nonneg x))

/-- The two radial factors are compared after including the extra
inverse radius. This also covers the unweighted floor contribution. -/
def RadialMove (v u : ℝ → ℝ) : Prop :=
  ∀ {η r s : ℝ}, 0 < η → 2*η < r → |s-r| ≤ η → v r / r ≤ 8*u s

theorem singular_move (ε : ℝ) : RadialMove (w ε) (singular ε) :=
  fun p h d => (cost_compare ε p h d).2

theorem floor_move : RadialMove (fun _ => 1) (fun s => s⁻¹) := by
  intro η r s p h d
  obtain ⟨a,b,_,c⟩ := radii p h d
  field_simp
  linarith

theorem beta_transfer {x y : Y} (a : ‖y-x‖ ≤ 1) :
    beta x.1 ≤ exp 1 * beta y.1 := by
  have b : |y.1-x.1| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le (y-x)).trans a
  simpa only [add_sub_cancel] using beta_move x.1 (y.1-x.1) b

theorem primed_point (c : Annulus h R χ) (d : Change.Harmonic.Profile u) (j : RadialMove v u)
    (a : SecondWeight η χ v W) (p : 0 < η) (s : η ≤ 1) (n : 0 ≤ α)
    (U : Y → ℝ) (x : Y × Y) :
    primed α W U x ≤ transferFactor * (rectangle η η (x.2-x.1) *
      dissipation α (Change.Harmonic.weight χ u) U x.2) := by
  have m := rectangle_nonneg p p (x.2-x.1)
  have k := Change.Harmonic.weight_pos c d x.2
  have tf := transferFactor_pos
  by_cases z : W x = 0
  · simp only [primed,z,zero_mul,zero_div,dissipation]
    positivity
  obtain ⟨g,i⟩ := a.active x z
  have f := a.near p z
  have y := beta_transfer (f.le.trans s)
  have e : |‖x.2.2‖-‖x.1.2‖| ≤ η :=
    (abs_norm_sub_norm_le _ _).trans ((norm_snd_le (x.2-x.1)).trans f.le)
  have v₁ := (rate_compare n p g e).2
  have v₂ := j p g e
  obtain ⟨r,t,_,_⟩ := radii p g e
  have b : 0 ≤ v ‖x.1.2‖ := by
    by_contra! w
    have o : 2 * beta x.1.1 * v ‖x.1.2‖ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (beta_pos _).le) w.le
    exact z (le_antisymm ((a.bound _).trans (mul_nonpos_of_nonpos_of_nonneg o m)) (a.nonneg _))
  have h₁ := d.pos _ t
  have h₂ := beta_pos x.2.1
  let S := ∑ j, rotation j U x.2 ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    primed α W U x ≤ (2 * beta x.1.1 * v ‖x.1.2‖ * rectangle η η (x.2-x.1)) *
        (α / ‖x.1.2‖^3) / ‖x.1.2‖ * S := by
      unfold primed
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (a.bound _) (by positivity)) r.le) hS
    _ = 2 * beta x.1.1 * (v ‖x.1.2‖ / ‖x.1.2‖) * rectangle η η (x.2-x.1) *
        (α / ‖x.1.2‖^3) * S := by ring
    _ ≤ 2 * (exp 1 * beta x.2.1) * (8*u ‖x.2.2‖) * rectangle η η (x.2-x.1) *
        (8 * (α / ‖x.2.2‖^3)) * S := by gcongr
    _ = _ := by
      rw [transferFactor,dissipation,Change.Harmonic.weight,i]
      unfold S
      ring

end Energy
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change

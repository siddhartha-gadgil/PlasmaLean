/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedReaction

/-! # Velocity discrepancy after a spatial cutoff -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
variable {F H : Slots ℝ} {A : Set Space} {χ : Space → ℝ} {t R P C : ℝ}

theorem mask_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Slots E}
    (i : Fin 6) (h : Integrable (f i) (phaseMeasure t R A))
    (cc : Continuous χ) (bd : ∀ x, |χ x| ≤ 1) :
    Integrable (restrictSlots χ f i) (phaseMeasure t R A) :=
  h.bdd_smul 1 (show Continuous (fun y : XP => χ y.1.snd) by fun_prop).aestronglyMeasurable
    (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (bd _))

theorem force_norm (v X Y : Space) (hv : ‖v‖ ≤ 1) :
    ‖X + cross v Y‖ ≤ ‖X‖ + ‖Y‖ :=
  (norm_add_le ..).trans (add_le_add le_rfl
    ((norm_cross_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) hv)))

theorem lorentz (v X Y x y : Space) (hv : ‖v‖ ≤ 1) (q f h : ℝ) :
    ‖f • q • (X + cross v Y) - h • q • (x + cross v y)‖ ≤
      |q| * (|f-h| * (‖X‖+‖Y‖) + |h| * (‖X-x‖+‖Y-y‖)) := by
  have e : f • q • (X + cross v Y) - h • q • (x + cross v y) =
      (f-h) • q • (X + cross v Y) + h • q • ((X-x) + cross v (Y-y)) := by
    rw [show cross v (Y-y) = cross v Y - cross v y from map_sub (crossBilinear v) Y y]
    simp only [sub_smul,smul_add,smul_sub]
    abel
  rw [e]
  apply (norm_add_le ..).trans
  simp only [norm_smul,Real.norm_eq_abs]
  rw [mul_add,mul_left_comm |q| |f-h|,mul_left_comm |q| |h|]
  gcongr <;> exact force_norm _ _ _ hv

theorem kick_mask (q : Fin 6 → ℝ) (X Y x y : Spacetime → Space) (χ : Space → ℝ)
    (i : Fin 6) (z : XP) (hh : ‖H i z‖ ≤ C)
    (b : ‖X z.1‖ + ‖Y z.1‖ ≤ P) {d : ℝ}
    (l : |χ z.1.snd| * (‖X z.1-x z.1‖ + ‖Y z.1-y z.1‖) ≤ d) :
    ‖restrictSlots χ (kicks masses q X Y F - kicks masses q x y H) i z‖ ≤
      ‖q‖ * max P C * (|restrictSlots χ (F-H) i z| + d) := by
  simp only [restrictSlots,Pi.sub_apply,kicks,norm_smul,smul_eq_mul,Real.norm_eq_abs,abs_mul]
  rw [Real.norm_eq_abs] at hh
  refine (mul_le_mul_of_nonneg_left (lorentz _ _ _ _ _ (Average.V_bound (masses_pos i) z.2)
    (q i) (F i z) (H i z)) (abs_nonneg _)).trans ?_
  have p := (abs_nonneg _).trans hh
  have n := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans b
  have u := (mul_nonneg (abs_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans l
  have g : |q i| ≤ ‖q‖ := (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm q i)
  rw [mul_left_comm _ |q i|,mul_add,mul_left_comm _ |H i z|,← mul_assoc _ |F i z - H i z|,
    mul_assoc ‖q‖,mul_add (max P C),mul_comm (max P C) (_ * _)]
  gcongr <;> first | exact b.trans (le_max_left ..) | exact hh.trans (le_max_right ..)
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays

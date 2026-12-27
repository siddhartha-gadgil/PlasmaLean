/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTransferRegular
public import PlasmaLean.Design.CircularMovingGraphRelMildTerm

/-! # Compact, matched losses and reset gains on a momentum fiber -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
open Fields Set MeasureTheory Filter Topology Metric Mild Flight.Species RelFiber
open Kernel.Local.Reaction (place place_meas place_integral)
open scoped ENNReal NNReal




open PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace Window
variable (w : Window) (b : Calibrated) {e₀ : ℝ}

def eStar (e₀ : ℝ) (u : Cell) := max (w.number 2 u) e₀

def energy (y : Flight.Species.Momentum) := shellK (restEnergy Bosch.electron) y.2

def kinetic (u : Cell) :=
  ∫ x, w.χ x * clip w.M u (2,x) * shellK (restEnergy Bosch.electron) x

theorem kinetic_eq (u : Cell) :
    w.kinetic u = ∫ y, (w.hot b).take u y * energy y ∂μ := by
  rw [kinetic,← place_integral 2]
  apply integral_congr_ae
  filter_upwards with y
  change _ = (place 2 w.χ y * clip w.M u y) * energy y
  rcases y with ⟨i,x⟩
  by_cases h : i = 2
  · subst i; simp [place,energy]
  simp [place,h]

theorem take_diff {a : Block} (u v : Cell) :
    (∫ y, ‖a.take u y - a.take v y‖ ∂μ) = ‖a.loss u - a.loss v‖ := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (a.loss u) (a.loss v),a.loss_eq u,a.loss_eq v] with y e f g
  simp only [e,Pi.sub_apply,f,g]

include b in
theorem kinetic_reg : Reg (fun _ => w.kinetic) := by
  let a := w.hot b
  have c : Continuous energy :=
    (shellK_smooth (by linarith [mass_bounds.1] : 0 < restEnergy Bosch.electron)).continuous.comp
      continuous_snd
  obtain ⟨C,k⟩ := a.compact.exists_bound_of_continuousOn c.continuousOn
  let L := max C 0
  have pl : 0 ≤ L := le_max_right _ _
  have aux (u : Cell) (y : Flight.Species.Momentum) :
      ‖a.take u y * energy y‖ ≤ ‖a.take u y‖ * L := by
    rw [norm_mul]
    by_cases h : y ∈ a.window
    · exact mul_le_mul_of_nonneg_left ((k _ h).trans (le_max_left _ _)) (norm_nonneg _)
    simp [a.take_off u y h]
  have i (u : Cell) : Integrable (fun y => a.take u y * energy y) μ :=
    ((a.take_int u).norm.mul_const L).mono'
      ((a.take_int u).aestronglyMeasurable.mul c.aestronglyMeasurable)
      (Eventually.of_forall (aux u))
  have l : LipschitzWith ⟨L,pl⟩ w.kinetic := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm,dist_eq_norm,w.kinetic_eq b u,w.kinetic_eq b v,
      ← integral_sub (i u) (i v)]
    have d : ‖a.loss u - a.loss v‖ ≤ ‖u-v‖ := by simpa using a.loss_lip.norm_sub_le u v
    refine le_trans ?_ (mul_le_mul_of_nonneg_left d pl)
    rw [← take_diff,mul_comm,← integral_mul_const]
    refine norm_integral_le_of_norm_le (((a.take_int u).sub' (a.take_int v)).norm.mul_const _) ?_
    filter_upwards with y
    rw [← sub_mul,norm_mul]
    by_cases h : y ∈ a.window
    · exact mul_le_mul_of_nonneg_left ((k _ h).trans (le_max_left _ _)) (norm_nonneg _)
    simp [a,a.take_off u y h,a.take_off v y h]
  obtain ⟨M,pm,h⟩ := a.loss_size (p:=1)
  refine ⟨l.continuous.comp continuous_snd,⟨_,fun _ => l⟩,⟨M*L,by positivity⟩,fun t u => ?_⟩
  change ‖w.kinetic u‖ ≤ M*L
  rw [w.kinetic_eq b u]
  refine le_trans (norm_integral_le_of_norm_le ((a.take_int u).norm.mul_const L)
    (Eventually.of_forall (aux u))) ?_
  rw [integral_mul_const]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (h u)) pl
  rw [L1.norm_eq_integral_norm]
  exact le_of_eq (integral_congr_ae ((a.loss_eq u).mono fun _ j => congrArg norm j.symm))

include b in
theorem number_lip (i : Fin 6) :
    ∃ L : ℝ≥0, LipschitzWith L (w.number (p:=1) i) := by
  obtain ⟨L,h⟩ := (w.reset b.ash i i).count_lip (p:=1) (Or.inl rfl)
  have d : (w.reset b.ash i i).count (p:=1) = w.number i := funext (w.reset_count b.ash i i)
  exact ⟨L,d ▸ h⟩

include b in
theorem inverse_reg (p : 0 < e₀) : Reg (fun _ u => (w.eStar e₀ u)⁻¹) := by
  obtain ⟨L,h⟩ := w.number_lip b 2
  exact Reg.inv_floor (f:=fun _ => w.eStar e₀) p
    ((h.max_const e₀).continuous.comp continuous_snd)
    ⟨L,fun _ => h.max_const e₀⟩ (fun _ _ => le_max_right _ _)

def mean (e₀ : ℝ) (u : Cell) :=
  max (min (w.kinetic u / w.eStar e₀ u) (b.high.energy - 0.3)) (b.low.energy + 1)

theorem bounds (u : Cell) : w.mean b e₀ u ∈ Icc (b.low.energy + 1) (b.high.energy - 0.3) :=
  ⟨le_max_right _ _,max_le (min_le_right _ _) (by linarith [b.slope.1])⟩

theorem mean_lip (p : 0 < e₀) :
    ∃ L : ℝ≥0, LipschitzWith L (w.mean b e₀) := by
  obtain ⟨L,h⟩ := ((w.kinetic_reg b).mul (w.inverse_reg b p)).lip
  refine ⟨L,?_⟩
  unfold mean
  simpa only [div_eq_mul_inv] using
    ((h 0).min_const (b.high.energy-0.3)).max_const (b.low.energy+1)

theorem cold_inv (p : 0 < e₀) :
    Reg (fun _ u => (w.mean b e₀ u - b.low.energy)⁻¹) := by
  obtain ⟨L,h⟩ := w.mean_lip b p
  apply Reg.inv_floor (f:=fun _ u => w.mean b e₀ u - b.low.energy) zero_lt_one
    ((h.continuous.comp continuous_snd).sub continuous_const)
  · exact ⟨_,fun _ => h.sub (LipschitzWith.const _)⟩
  exact fun _ u => by linarith [(w.bounds b (e₀:=e₀) u).1]

theorem hot_inv (p : 0 < e₀) :
    Reg (fun _ u => (b.high.energy - w.mean b e₀ u)⁻¹) := by
  obtain ⟨L,h⟩ := w.mean_lip b p
  apply Reg.inv_floor (f:=fun _ u => b.high.energy - w.mean b e₀ u)
    (by norm_num : (0:ℝ) < 0.3) (continuous_const.sub (h.continuous.comp continuous_snd))
  · exact ⟨_,fun _ => (LipschitzWith.const _).sub h⟩
  exact fun _ u => by linarith [(w.bounds b (e₀:=e₀) u).2]

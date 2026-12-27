/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelGateRegular
public import PlasmaLean.Design.CircularMovingGraphRelReactionShell

/-! # Fast-helium momentum tests on the L¹ fiber -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer

open Fields Real MeasureTheory Set Filter Topology Metric Mild Flight.Species
open Kernel.Local.Reaction (Parameters species_ae events lossU birthU birthK)
open scoped ENNReal NNReal

namespace Window

variable (w : Window) {i : Fin 6} {φ : Space → ℝ} {B : ℝ}

/-- A windowed moment of the clipped local population in one species. -/
def weighted (i : Fin 6) (φ : Space → ℝ) (u : Cell) :=
  ∫ x, w.χ x * clip w.M u (i,x) * φ x

/-- Control of the window test only requires a bound where the multiplier
is nonzero. -/
theorem weighted_point (h : ∀ x, w.χ x ≠ 0 → ‖φ x‖ ≤ B) (p : 0 ≤ B)
    (x : Space) (a : ℝ) : ‖w.χ x * a * φ x‖ ≤ ‖a‖ * B := by
  by_cases e : w.χ x = 0
  · simpa only [e,zero_mul,norm_zero] using mul_nonneg (norm_nonneg a) p
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (w.input x).1]
  exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg a) (w.input x).2) (h x e)
    (norm_nonneg _) (norm_nonneg _)

/-- Integrable majorant on the fixed input window. -/
theorem weighted_major (h : ∀ x, w.χ x ≠ 0 → ‖φ x‖ ≤ B) (p : 0 ≤ B)
    (i : Fin 6) (u : Cell) :
    ∀ᵐ x, ‖w.χ x * clip w.M u (i,x) * φ x‖ ≤
      (closedBall (0:Space) w.W).indicator (fun _ => w.M * B) x := by
  filter_upwards [species_ae (clip_box w.mp u) i] with x a
  by_cases d : x ∈ closedBall (0:Space) w.W
  · rw [indicator_of_mem d]
    exact (w.weighted_point h p x _).trans (mul_le_mul_of_nonneg_right
      ((Real.norm_of_nonneg a.1).le.trans a.2) p)
  · simp [d,w.cut x d]

/-- The weighted moment is an absolutely convergent integral. -/
theorem weighted_int (m : Measurable φ) (h : ∀ x, w.χ x ≠ 0 → ‖φ x‖ ≤ B)
    (p : 0 ≤ B) (i : Fin 6) (u : Cell) :
    Integrable (fun x => w.χ x * clip w.M u (i,x) * φ x) := by
  have a : Measurable (fun x : Space => clip w.M u (i,x)) :=
    (Lp.stronglyMeasurable _).measurable.comp (measurable_const.prodMk measurable_id)
  have b : Integrable ((closedBall (0:Space) w.W).indicator (fun _ => w.M * B)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  exact b.mono' ((w.meas.mul a).mul m).aestronglyMeasurable (w.weighted_major h p i u)

/-- The L¹ norm of a single species is at most that of the whole fiber. -/
theorem species_norm (i : Fin 6) (u : Cell) :
    (∫ x, ‖u (i,x)‖) ≤ ‖u‖ := by
  rw [L1.norm_eq_integral_norm,integral_prod _ (L1.integrable_coeFn u).norm,integral_count]
  exact Finset.single_le_sum (f := fun j => ∫ x, ‖u (j,x)‖)
    (fun _ _ => integral_nonneg fun _ => norm_nonneg _) (Finset.mem_univ i)

/-- Uniform L¹ Lipschitz constant equal to the size of the test. -/
theorem weighted_lip (m : Measurable φ) (h : ∀ x, w.χ x ≠ 0 → ‖φ x‖ ≤ B)
    (p : 0 ≤ B) (i : Fin 6) : LipschitzWith ⟨B,p⟩ (w.weighted i φ) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm,dist_eq_norm,weighted,weighted,
    ← integral_sub (w.weighted_int m h p i u) (w.weighted_int m h p i v)]
  let d := clip w.M u - clip w.M v
  have l : ‖d‖ ≤ ‖u-v‖ := by simpa using (clip_lip w.M).norm_sub_le u v
  have a := Measure.ae_count_iff.mp (L1.integrable_coeFn d).prod_right_ae i
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((species_norm i d).trans l) p)
  rw [mul_comm,← integral_mul_const]
  refine norm_integral_le_of_norm_le (a.norm.mul_const _) ?_
  filter_upwards [species_ae (Lp.coeFn_sub (clip w.M u) (clip w.M v)) i] with x e
  rw [← sub_mul,← mul_sub]
  exact (w.weighted_point h p x _).trans_eq (by rw [show d (i,x) = _ from e];rfl)

/-- A bounded windowed moment defines regular scalar feedback. -/
theorem weighted_reg (m : Measurable φ) (h : ∀ x, w.χ x ≠ 0 → ‖φ x‖ ≤ B)
    (p : 0 ≤ B) (i : Fin 6) : Reg (fun _ => w.weighted i φ) := by
  have l := w.weighted_lip m h p i
  have b : Integrable ((closedBall (0:Space) w.W).indicator (fun _ => w.M * B)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  refine ⟨l.continuous.comp continuous_snd,⟨_,fun _ => l⟩,
    ⟨∫ x, (closedBall (0:Space) w.W).indicator (fun _ => w.M * B) x,?_⟩,fun t u => ?_⟩
  · exact integral_nonneg (indicator_nonneg (fun _ _ => mul_nonneg w.mp p))
  · exact norm_integral_le_of_norm_le b (w.weighted_major h p i u)

/-- The same regularity estimate includes the unweighted count. -/
theorem count_reg (i : Fin 6) : Reg (fun _ => w.number (p := 1) i) := by
  have e : w.number (p := 1) i = w.weighted i (fun _ => 1) := by
    funext u
    simp [number,weighted]
  rw [e]
  exact w.weighted_reg
    (φ := fun _ => 1) measurable_const (B := 1) (fun _ _ => by simp) zero_le_one i

/-- Positivity of the clipped count on arbitrary fibers. -/
theorem count_positive (i : Fin 6) (u : Cell) : 0 ≤ w.number i u :=
  integral_nonneg_of_ae ((species_ae (clip_box w.mp u) i).mono fun x h =>
    mul_nonneg (w.input x).1 h.1)

end Window

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer

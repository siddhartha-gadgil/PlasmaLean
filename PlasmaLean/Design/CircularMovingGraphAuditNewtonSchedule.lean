/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNewtonScaled
public import PlasmaLean.Design.CircularIterationSchedule

/-! # A dyadic strip and defect schedule for the small-twist iteration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open RotationSeries

namespace NewtonAudit

/-- The decline of the normalized defect beats the loss of sixteen powers. -/
def errorAt (e : ℝ) (n : ℕ) := e*((1/2:ℝ)^n)^18

def widthAt (w d : ℝ) (n : ℕ) := w-8*d+8*cut d n

theorem errorAt_zero (e : ℝ) : Tendsto (errorAt e) atTop (𝓝 0) := by
  simpa only [zero_pow (by norm_num : (18:ℕ) ≠ 0),mul_zero] using!
    ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).pow 18).const_mul e

theorem widthAt_next (w d : ℝ) (n : ℕ) :
    widthAt w d (n+1) = widthAt w d n - 4*cut d n := by
  unfold widthAt
  rw [cut_succ]
  ring

/-- The two position and tangent budgets are each `a`. -/
structure Plan (w σ ε C e d a : ℝ) : Prop where
  first : 0 < d
  narrow : d ≤ w/16
  unit : d ≤ 1
  error : 0 ≤ e
  cutoff : e ≤ ε*d^9
  improve : C*e ≤ d^16/2^18
  cost : C*e ≤ a*d^9/2
  pos : 0 ≤ a
  close : a ≤ σ/4

variable {w σ ε C e d a : ℝ}

theorem plan (pw : 0 < w) (ps : 0 < σ) (pε : 0 < ε) (one : 1 ≤ C) :
    ∃ d δ L : ℝ, 0 < δ ∧ 1 ≤ L ∧ ∀ e : ℝ, 0 ≤ e → e ≤ δ →
      Plan w σ ε C e d (L*e/2) := by
  have pc : 0 < C := by linarith
  let d := min 1 w / 16
  have pd : 0 < d := by unfold d; positivity
  let L := 1+4*C/d^9
  have pl : 0 < L := by unfold L; positivity
  refine ⟨d,min (ε*d^9) (min (d^16/2^18/C) (σ/2/L)),L,by positivity,
    le_add_of_nonneg_right (by positivity),?_⟩
  intro e pe h
  obtain ⟨h₀,h₁,h₂⟩ := (le_min_iff.mp h).imp_right le_min_iff.mp
  refine ⟨pd,div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num),
    by unfold d; linarith [min_le_left (1:ℝ) w],pe,h₀,?_,?_,by positivity,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ pc).mp h₁
  · have h' : 4*C ≤ L*d^9 := by
      unfold L
      rw [add_mul,div_mul_cancel₀ _ (by positivity)]
      exact le_add_of_nonneg_left (by positivity)
    linarith [mul_le_mul_of_nonneg_right h' pe]
  · linarith [(le_div_iff₀ pl).mp h₂]

namespace Plan
variable (h : Plan w σ ε C e d a)
include h

theorem widths (n : ℕ) :
    w/2 ≤ widthAt w d n ∧ widthAt w d n ≤ w ∧
    cut d n ≤ 1 ∧ cut d n < widthAt w d n/4 := by
  have p := cut_pos h.first n
  have u := cut_le h.first n
  unfold widthAt
  exact ⟨by linarith [h.narrow],by linarith,u.trans h.unit,by linarith [h.narrow]⟩

omit h in
private theorem rate (n k : ℕ) (le : k ≤ 18) : ((1/2:ℝ)^n)^18 ≤ ((1/2:ℝ)^n)^k :=
  pow_le_pow_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) le

theorem eligible (n : ℕ) : 0 ≤ errorAt e n ∧ errorAt e n ≤ ε*(cut d n)^9 := by
  have pe := h.error
  unfold errorAt cut
  refine ⟨by positivity,?_⟩
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul h.cutoff (rate n 9 (by norm_num)) (by positivity) (pe.trans h.cutoff)

theorem quadratic (n : ℕ) : C*(errorAt e n)^2/(cut d n)^16 ≤ errorAt e (n+1) := by
  have pe := h.error
  rw [div_le_iff₀ (pow_pos (cut_pos h.first n) _)]
  apply le_trans (b := (d^16/2^18)*((1/2:ℝ)^n)^16*errorAt e n)
  · rw [sq,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (h.eligible n).1
    rw [errorAt,← mul_assoc]
    exact mul_le_mul h.improve (rate n 16 (by norm_num)) (by positivity) (by positivity)
  unfold errorAt cut
  rw [pow_succ (1/2:ℝ) n]
  exact le_of_eq (by ring)

theorem change (n : ℕ) :
    C*errorAt e n/(cut d n)^8 ≤ cut a n/2 ∧ C*errorAt e n/(cut d n)^9 ≤ cut a n/2 := by
  have pa := h.pos
  have p := cut_pos h.first n
  have one := (h.widths n).2.2.1
  have q : C*errorAt e n ≤ cut a n/2*(cut d n)^9 := by
    rw [errorAt,← mul_assoc]
    exact (mul_le_mul h.cost (rate n 10 (by norm_num)) (by positivity)
      (by have := h.first; positivity)).trans (le_of_eq (by unfold cut; ring))
  refine ⟨(div_le_iff₀ (by positivity)).mpr (q.trans ?_),(div_le_iff₀ (by positivity)).mpr q⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p.le one (by norm_num))
    (by unfold cut; positivity)

end Plan

end NewtonAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

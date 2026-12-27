/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnIntegratedLaw
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonicDrift
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateBound

/-! # Young estimates on a fixed momentum annulus -/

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

namespace Energy

open Change.Harmonic

theorem square_interaction {W U Q E M N : ℝ}
    (w : 0 ≤ W) (h : ‖U‖ ≤ M) (g : ‖Q‖ ≤ N) :
    2*W*U*(Q+E) ≤ 2*M*N*W + 2*M*W*|E| := by
  rw [Real.norm_eq_abs] at h g
  have e : U*(Q+E) ≤ M*(N+|E|) := (le_abs_self (U*(Q+E))).trans (by
    rw [abs_mul]
    exact mul_le_mul h ((abs_add_le _ _).trans (add_le_add g le_rfl))
      (abs_nonneg _) ((abs_nonneg _).trans h))
  linear_combination 2 * W * e

theorem square_rotation {w r L B : ℝ} (p : 0 < r) (a : 0 ≤ w)
    (h : w ≤ B) (l : r⁻¹ ≤ L) (D C : Fin 3 → ℝ) :
    -(2*w*r*(∑ j, (D j)^2)) - 2*w*(∑ j, D j*C j) ≤
      -(w*r*(∑ j, (D j)^2)) + (B*L)*(∑ j, |C j|^2) := by
  apply (square_young a p.le D C (fun e => (p.ne' e).elim)).trans
  apply add_le_add le_rfl
  simp_rw [sq_abs,div_eq_mul_inv,← Finset.sum_mul]
  rw [mul_comm _ r⁻¹,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h l (by positivity) (a.trans h))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

variable {W U N G E : Y → ℝ} {V : Y → Y} {C : Fin 3 → Y → ℝ}
    {α R B M Q : ℝ} {A : Set Y}

def penalty (M B R α : ℝ) (E : Y → ℝ) (C : Fin 3 → Y → ℝ) (x : Y) :=
  2*M*B*|E x| + (B*(R^3/α))*(∑ j, |C j x|^2)

theorem penalty_nonneg (m : 0 ≤ M) (w : 0 ≤ B) (r : 0 ≤ R) (p : 0 < α) (x : Y) :
    0 ≤ penalty M B R α E C x := by
  unfold penalty
  positivity

theorem cost_point (p : 0 < α) (r : 0 ≤ R) (w : 0 ≤ B)
    (x : Y) (a : 0 ≤ W x) (h : W x ≤ B) (u : ‖U x‖ ≤ M) (q : ‖G x‖ ≤ Q)
    (s : W x ≠ 0 → x ∈ A ∧ 0 < ‖x.2‖ ∧ ‖x.2‖ ≤ R ∧ N x = α/‖x.2‖^3) :
    squareSpace W U N G E V C x + dissipation α W U x ≤
      fderiv ℝ W x (V x)*U x^2 + (2*M*Q)*W x + A.indicator (penalty M B R α E C) x := by
  have m := (norm_nonneg _).trans u
  by_cases k : W x = 0
  · simp only [squareSpace,dissipation,k,mul_zero,zero_mul,sub_zero,add_zero]
    exact le_add_of_nonneg_right (indicator_nonneg (fun z _ =>
      penalty_nonneg m w r p z) x)
  obtain ⟨tx,l,d,f⟩ := s k
  have pos : 0 < N x := by rw [f]; positivity
  have j : (N x)⁻¹ ≤ R^3/α := by
    rw [f,inv_div]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ l.le d 3) p.le
  have e := square_rotation pos a h j (fun i => rotation i U x) (fun i => C i x)
  have b := square_interaction (E:=E x) a u q
  have z : 2*M*W x*|E x| ≤ 2*M*B*|E x| := by gcongr
  rw [indicator_of_mem tx,squareSpace,dissipation,← f,penalty]
  linarith only [e,b,z]

end Energy

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild

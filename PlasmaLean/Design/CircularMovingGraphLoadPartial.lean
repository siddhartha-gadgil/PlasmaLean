/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLoadMass
public import PlasmaLean.Design.CircularMovingGraphLoadFourier

/-! # Control of arbitrary periodic traces outside a finite band -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open CurvedFace

open CoilControl.SmoothBoundary

open scoped ContDiff


open Frequency CoilControl PhaseData


namespace Load

variable {i j : CurvedFace} {U V : Plane → Plane}

theorem partial_bound (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map))
    (frame : GraphMetric.MovedFrame U V) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset FaceMode) (h : Label) (E : ℝ),
      ContDiff ℝ 1 h → Periodic h → (∀ k, R k 0 < 6 → loadCoeff h k = 0) →
      Bounded i j U V h E → modeMass S (loadCoeff h) ≤ C * E := by
  have dir (d : Plane) (hd : d = (1,0) ∨ d = (0,1)) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ) (h : Label) (E : ℝ),
        ContDiff ℝ 1 h → Periodic h → Bounded i j U V h E →
        angularTest h (Complex.reCLM ∘ facePoly S a) d = (2*π)^2 * modeMass S a →
        modeMass S a ≤ C * E := by
    obtain ⟨C,pc,go⟩ := bound_direction off frame hd
    refine ⟨C / ((2*π)^2)^2,by positivity,?_⟩
    intro S a h E ch ph test ev
    have t := go S a h E ch ph test
    rw [ev,mul_pow] at t
    have p : 0 ≤ modeMass S a :=
      Finset.sum_nonneg fun k _ => mul_nonneg (zero_le_one.trans (one_le k 0)) (sq_nonneg _)
    rcases p.eq_or_lt with zero|pos
    · rw [← zero]
      exact mul_nonneg (by positivity) ((weightedRow_nonneg i h).trans test.1)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ pos
    linarith only [t]
  obtain ⟨B,pB,first⟩ := dir (1,0) (.inl rfl)
  obtain ⟨D,pD,second⟩ := dir (0,1) (.inr rfl)
  refine ⟨6*(B+D)+1,by positivity,?_⟩
  intro S h E ch ph zero test
  have x := first S (dualMode (loadCoeff h) Prod.fst) h E ch ph test
    (by rw [dual_mode_mass,partial_test_fst S ch ph])
  have y := second S (dualMode (loadCoeff h) Prod.snd) h E ch ph test
    (by rw [dual_mode_mass,partial_test_snd S ch ph])
  have z : 6 * (∑ k ∈ S, ‖loadCoeff h k‖^2) ≤ modeMass S (loadCoeff h) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    by_cases low : R k 0 < 6
    · simp [zero k low]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt low) (sq_nonneg _)
  linarith only [split_mass S (loadCoeff h),x,y,z,(weightedRow_nonneg i h).trans test.1]

theorem full_high (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map))
    (frame : GraphMetric.MovedFrame U V) {J : Label} (cj : Continuous J) :
    ∃ (L : Finset FaceMode) (C : ℝ), 0 < C ∧
      ∀ (S : Finset FaceMode) (h : Label) (E : ℝ), ContDiff ℝ 1 h → Periodic h →
      (∀ k ∈ L, loadCoeff h k = 0) → 0 ≤ E → Test i j U h E → Test i j V h E →
      modeMass S (loadCoeff h) ≤ C * (E + potential J h) := by
  obtain ⟨C,pc,est⟩ := partial_bound off frame
  obtain ⟨D,_,sh⟩ := full_shift i cj
  obtain ⟨L,band⟩ := load_band (max 6 (2*C*D))
  refine ⟨L,2*C,by positivity,?_⟩
  intro S h E ch ph zero pe tx ty
  have m := weightedRow_nonneg i h
  have up : ∀ W, Test i j W h E → Test i j W h (E + weightedRow i h h) := by
    intro W test u cu ku zu
    exact (test u cu ku zu).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right m) (integral_nonneg fun _ => sq_nonneg _))
  refine absorb ch.continuous (C := C) (D := D)
    (fun k hk => zero k (band k (lt_max_of_lt_right hk))) ?_ S
  intro T
  apply (est T h _ ch ph (fun k hk => zero k (band k (lt_max_of_lt_left hk)))
    ⟨le_add_of_nonneg_left pe,up _ tx,up _ ty⟩).trans
  exact mul_le_mul_of_nonneg_left (by linarith [sh h ch.continuous]) pc.le

end Load
end Persist
end PlasmaLean.Circular.Construction.Flow

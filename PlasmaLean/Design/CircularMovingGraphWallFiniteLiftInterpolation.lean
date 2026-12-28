/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteLiftMoment

/-! # The cubic interpolation bound on a two-dimensional torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace FiniteLift


variable {f : Label}

theorem midpoint (S : Finset FaceMode) {x y z : FaceMode → ℝ}
    (px : ∀ k, 0 ≤ x k) (py : ∀ k, 0 ≤ y k) (pz : ∀ k, 0 ≤ z k)
    (e : ∀ k, x k ^ 2 = y k * z k) :
    (∑ k ∈ S, x k)^2 ≤ (∑ k ∈ S, y k) * ∑ k ∈ S, z k := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun k => √(y k)) (fun k => √(z k))
  have l (k) : √(y k) * √(z k) = x k := by rw [←sqrt_mul (py k),←e k,sqrt_sq (px k)]
  simp only [l,sq_sqrt (py _),sq_sqrt (pz _)] at h
  exact h

theorem cubic {A B C H : ℝ} (p : 0 ≤ A) (q : 0 ≤ H)
    (l : A^2 ≤ B*C) (m : B^2 ≤ H*A) : A^3 ≤ H*C^2 := by
  rcases p.eq_or_lt with e|a
  · rw [←e]
    simpa using mul_nonneg q (sq_nonneg C)
  apply (mul_le_mul_iff_right₀ a).mp
  calc
    _ = (A^2)^2 := by ring
    _ ≤ (B*C)^2 := pow_le_pow_left₀ (sq_nonneg _) l _
    _ = B^2*C^2 := by rw [mul_pow]
    _ ≤ H*A*C^2 := mul_le_mul_of_nonneg_right m (sq_nonneg _)
    _ = _ := by ring

/-- Interpolate twice, using the intermediate weights R⁴ and R⁻².
The remaining loss R⁻⁴ is summable on the two-dimensional lattice. -/
theorem finite_interpolation (f : Label) (S : Finset FaceMode) :
    (∑ k ∈ S, Frequency.R k 0 ^ 1 * ‖loadCoeff f k‖)^3 ≤
      (∑ k ∈ S, Frequency.R k 0 ^ 7 * ‖loadCoeff f k‖) *
        ((∑ k ∈ S, ‖loadCoeff f k‖^2) * ∑ k ∈ S, 1 / Frequency.R k 0 ^ 4) := by
  let c := fun k => ‖loadCoeff f k‖ / Frequency.R k 0 ^ 2
  have cp (k) : 0 ≤ c k := div_nonneg (norm_nonneg _) (sq_nonneg _)
  have tp (k : FaceMode) : 0 ≤ 1 / Frequency.R k 0 ^ 4 := by positivity
  have a := midpoint S (summand_nonneg 1 f) (summand_nonneg 4 f) cp (by
    intro k
    have p := positive k
    unfold c
    field_simp)
  have b := midpoint S (summand_nonneg 4 f) (summand_nonneg 7 f) (summand_nonneg 1 f)
    (fun _ => by ring)
  have h := midpoint S cp (fun k => sq_nonneg ‖loadCoeff f k‖) tp (by
    intro k
    have p := positive k
    unfold c
    field_simp)
  have p := Finset.sum_nonneg (s:=S) (fun k _ => summand_nonneg 7 f k)
  exact (cubic (Finset.sum_nonneg (fun _ _ => summand_nonneg ..)) p a b).trans
    (mul_le_mul_of_nonneg_left h p)

def lattice := ∑' k : FaceMode, 1 / Frequency.R k 0 ^ 4

theorem lattice_nonneg : 0 ≤ lattice := tsum_nonneg fun _ => by positivity

theorem Regular.interpolate (u : Regular f) :
    size 1 f ^ 3 ≤ size 7 f * (Load.traceMass f * lattice) := by
  have s := Load.trace_sum u.continuous
  apply le_of_tendsto ((u.summable (by norm_num : 1 ≤ 7)).hasSum.pow 3)
  filter_upwards with S
  apply (finite_interpolation f S).trans
  have p : 0 ≤ ∑ k ∈ S, 1 / Frequency.R k 0 ^ 4 := Finset.sum_nonneg (fun _ _ => by positivity)
  apply mul_le_mul (u.high.sum_le_tsum S (fun _ _ => summand_nonneg ..))
    _ (mul_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) p) (size_nonneg ..)
  rw [←s.tsum_eq]
  exact mul_le_mul (s.summable.sum_le_tsum S (fun _ _ => sq_nonneg _))
    (tail_summable.sum_le_tsum S (fun _ _ => by positivity)) p
    (tsum_nonneg (fun _ => sq_nonneg _))


end FiniteLift
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

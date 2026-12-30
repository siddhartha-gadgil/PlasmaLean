/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditJointJet

/-! # Uniform linear bounds on all classical derivatives of a compact lift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open Frequency Forms Contract
open scoped ContDiff
namespace LiftAudit

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {n k : ℕ}
    {D : X →ₗ[ℝ] (Space → Space)} {L : Set Space}

theorem jet_bound (h : ContDiff ℝ n (fun z : X × Space => D z.1 z.2))
    (c : IsCompact L) (fix : ∀ x y, y ∉ L → D x y = 0) (m : k ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖iteratedFDeriv ℝ k (D x) y‖ ≤ C * ‖x‖ := by
  obtain ⟨δ,M,p,a⟩ := tube_bound h m c
  have g := half_pos p
  refine ⟨max 1 M / (δ/2), div_pos (lt_max_of_lt_left one_pos) g, fun x y => ?_⟩
  by_cases e : x = 0
  · simp [e]
  by_cases d : y ∈ L
  · have q := norm_pos_iff.mpr e
    have pos := div_pos g q
    have w : (δ/2/‖x‖) • x ∈ ball (0:X) δ := by
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg pos.le,
        div_mul_cancel₀ _ q.ne']
      exact half_lt_self p
    have v : ContDiff ℝ k (D x) :=
      (h.comp (contDiff_const (c:=x) |>.prodMk contDiff_id)).of_le (by exact_mod_cast m)
    have b := (a _ w y d).trans (le_max_right 1 M)
    rw [map_smul,iteratedFDeriv_const_smul_apply v.contDiffAt,
      norm_smul,Real.norm_of_nonneg pos.le,div_mul_eq_mul_div] at b
    rw [div_mul_eq_mul_div,le_div_iff₀ g,mul_comm]
    exact (div_le_iff₀ q).mp b
  have su : tsupport (D x) ⊆ L := by
    refine closure_minimal (fun y u => ?_) c.isClosed
    exact by_contra fun v => u (fix x y v)
  have z : iteratedFDeriv ℝ k (D x) y = 0 :=
    by_contra fun u => d (su (support_iteratedFDeriv_subset k u))
  rw [z,norm_zero]
  exact mul_nonneg (div_nonneg ((le_max_left _ _).trans' zero_le_one) g.le) (norm_nonneg _)

theorem uniform_bound (h : ContDiff ℝ n (fun z : X × Space => D z.1 z.2))
    (c : IsCompact L) (fix : ∀ x y, y ∉ L → D x y = 0) :
    ∃ C > (0:ℝ), ∀ k ≤ n, ∀ x y, ‖iteratedFDeriv ℝ k (D x) y‖ ≤ C * ‖x‖ := by
  choose M p a using fun j : Fin (n+1) => jet_bound h c fix (Nat.le_of_lt_succ j.isLt)
  obtain ⟨C,b⟩ := (finite_range M).bddAbove
  refine ⟨C,(p 0).trans_le (b (mem_range_self _)),fun k e x y => ?_⟩
  let j : Fin (n+1) := ⟨k,Nat.lt_succ_of_le e⟩
  exact (a j x y).trans (mul_le_mul_of_nonneg_right (b (mem_range_self j)) (norm_nonneg _))

end LiftAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

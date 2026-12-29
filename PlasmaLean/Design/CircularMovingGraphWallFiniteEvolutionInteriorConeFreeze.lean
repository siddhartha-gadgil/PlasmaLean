/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorConeLinear

/-! # Symmetrization along a prescribed solution -/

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
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Interior

namespace Cone

open TauCeti TauCeti.SymmetricHyperbolic

open Matrix Hyperbolic

variable {ι : Type} [Fintype ι]
    {M : Option (Fin 3) → ℝ × Space → Matrix ι ι ℝ}
    {u : ℝ × Space → ι → ℝ}
    {z : ℝ × Space}

variable [DecidableEq ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}
    {v : ℝ × Space → ι → ℝ} {S : Set (ℝ × Space)} {K : Set Space}
    {T t : ℝ} {x : Space}

/-- Freeze the symmetrized coefficients at a solution u. The sign is
negative because the evolution equation places A on the right. -/
def freeze (A : Coeff ι) (ν : ι → (ι → ℝ) → ℝ) (u : ℝ × Space → ι → ℝ) :
    Option (Fin 3) → ℝ × Space → Matrix ι ι ℝ
  | none, z => diagonal (fun i => ν i (u z))
  | some a, z => of (fun i j => -(ν i (u z) * A a i j z.2 (u z)))

theorem freeze_symm (h : Symmetric A ν) (u : ℝ × Space → ι → ℝ)
    (z : ℝ × Space) (a : Option (Fin 3)) : (freeze A ν u a z).IsSymm := by
  cases a with
  | none => exact isSymm_diagonal _
  | some a =>
    apply Matrix.ext
    intro i j
    exact congrArg Neg.neg (h.symm a j i _ _)

theorem freeze_smooth (h : Symmetric A ν) (k : ContDiffAt ℝ 2 u z)
    (a : Option (Fin 3)) (i j : ι) :
    ContDiffAt ℝ 2 (fun y => freeze A ν u a y i j) z := by
  have q : ContDiffAt ℝ 2 (fun y => ν i (u y)) z :=
    ((h.metric i).of_le (by simp)).contDiffAt.comp z k
  cases a with
  | none =>
    by_cases e : i = j
    · simpa [freeze,← e] using q
    simp only [freeze,diagonal_apply_ne _ e]
    exact contDiffAt_const
  | some a =>
    exact (q.mul (((h.smooth a i j).of_le (by simp)).contDiffAt.comp z
      (contDiffAt_snd.prodMk k))).neg

omit [DecidableEq ι] in
theorem square_lower (w : ι → ℝ) : ‖w‖^2 ≤ ∑ i, (w i)^2 := by
  have j : 0 ≤ ∑ i, (w i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (Real.le_sqrt (norm_nonneg _) j).mp
  apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr
  intro i
  apply (Real.le_sqrt (norm_nonneg _) j).mpr
  rw [Real.norm_eq_abs,sq_abs]
  exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem freeze_lower {δ : ℝ} (p : 0 < δ) (h : ∀ i w, δ ≤ ν i w)
    (A : Coeff ι) (u : ℝ × Space → ι → ℝ) (z : ℝ × Space) (w : ι → ℝ) :
    δ * ‖w‖^2 ≤ w ⬝ᵥ (freeze A ν u none z *ᵥ w) := by
  refine (mul_le_mul_of_nonneg_left (square_lower w) p.le).trans ?_
  simp only [Finset.mul_sum,freeze,dotProduct,mulVec_diagonal]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ν i (u z) * (w i)^2 := mul_le_mul_of_nonneg_right (h _ _) (sq_nonneg _)
    _ = _ := by ring

end Cone

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

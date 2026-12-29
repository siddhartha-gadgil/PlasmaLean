/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorConeMatrix

/-! # Uniform relative bounds for local symmetric systems -/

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

/-- The coefficient and first derivative terms are controlled on any
compact cylinder, by homogeneity in the last two arguments. -/
def pair (M : Option (Fin 3) → ℝ × Space → Matrix ι ι ℝ)
    (z : ℝ × Space) (w r : ι → ℝ) :=
  (current M z w,work M z w r)

theorem pair_scale (w r : ι → ℝ) (a : ℝ) :
    pair M z (a • w) (a • r) = a^2 • pair M z w r := by
  ext i
  · change (a • w) ⬝ᵥ (M (some i) z *ᵥ (a • w)) = a^2 * (w ⬝ᵥ (M (some i) z *ᵥ w))
    rw [smul_dotProduct,mulVec_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    ring
  change work M z (a • w) (a • r) = a^2 * work M z w r
  simp only [work,smul_dotProduct,mulVec_smul,dotProduct_smul,smul_eq_mul]
  ring

theorem pair_regular (h : ∀ a i j, ContDiffAt ℝ 2 (fun y => M a y i j) z)
    (w r : ι → ℝ) : ContDiffAt ℝ 1
      (fun p : (ℝ × Space) × (ι → ℝ) × (ι → ℝ) => pair M p.1 p.2.1 p.2.2) (z,w,r) := by
  have v (i : ι) : ContDiffAt ℝ 1
      (fun p : (ℝ × Space) × (ι → ℝ) × (ι → ℝ) => p.2.1 i) (z,w,r) :=
    contDiffAt_pi.mp (contDiffAt_fst.comp _ contDiffAt_snd) i
  have q (i : ι) : ContDiffAt ℝ 1
      (fun p : (ℝ × Space) × (ι → ℝ) × (ι → ℝ) => p.2.2 i) (z,w,r) :=
    contDiffAt_pi.mp (contDiffAt_snd.comp _ contDiffAt_snd) i
  apply ContDiffAt.prodMk
  · apply (contDiffAt_piLp 2).mpr
    intro a
    simp only [current,WithLp.ofLp_toLp,mulVec,dotProduct]
    refine ContDiffAt.sum fun i _ => (v i).mul (ContDiffAt.sum fun j _ => ?_)
    exact (((h (some a) i j).of_le (by norm_num)).comp _ contDiffAt_fst).mul (v j)
  simp only [work,mulVec,dotProduct]
  refine ContDiffAt.add (ContDiffAt.sum fun i _ =>
    (v i).mul (ContDiffAt.sum fun j _ => ContDiffAt.mul ?_ (v j))) (contDiffAt_const.mul
      (ContDiffAt.sum fun i _ => (v i).mul (q i)))
  simp only [coefficientRate,Matrix.sum_apply,of_apply]
  refine ContDiffAt.sum fun a _ => ?_
  exact (((h a i j).fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiffAt_const (c := direction a))).comp (z,w,r) contDiffAt_fst

theorem pair_bound {S : Set (ℝ × Space)} (k : IsCompact S)
    (h : ∀ z ∈ S, ∀ a i j, ContDiffAt ℝ 2 (fun y => M a y i j) z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, ∀ w r, ‖pair M z w r‖ ≤ C * ‖(w,r)‖^2 := by
  let B := closedBall (0 : (ι → ℝ) × (ι → ℝ)) 1
  let g := fun p : (ℝ × Space) × (ι → ℝ) × (ι → ℝ) => pair M p.1 p.2.1 p.2.2
  have c : ContinuousOn g (S ×ˢ B) :=
    fun p hp => (pair_regular (h _ hp.1) _ _).continuousAt.continuousWithinAt
  obtain ⟨C,b⟩ := (k.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn c
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro y hy w r
  let u := (w,r)
  have m : ‖u‖⁻¹ • u ∈ B := by
    rw [show B = closedBall _ _ from rfl,mem_closedBall_zero_iff]
    by_cases e : u = 0
    · simp [e]
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr e)]
  have d : ‖u‖ • ‖u‖⁻¹ • u = u := by
    by_cases e : u = 0
    · simp [e]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr e) u
  have j : pair M y w r = ‖u‖^2 • g (y,‖u‖⁻¹ • u) := by
    rw [← pair_scale (M := M) (z := y) (‖u‖⁻¹ • u).1 (‖u‖⁻¹ • u).2 ‖u‖]
    exact congrArg (fun z => pair M y z.1 z.2) d.symm
  rw [j,norm_smul,Real.norm_of_nonneg (sq_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right ((b _ ⟨hy,m⟩).trans (le_max_left _ _)) (sq_nonneg _)

end Cone

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

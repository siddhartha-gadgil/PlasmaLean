/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Functional

/-! # Uniform gradient tests for finite Fourier expansions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i j : CurvedFace} {X Y : Map3} {f g : Label}
variable {U V : Plane → Plane} {w r s : Label} {E : ℝ}

/-- Extending each finite test away from the other face costs a constant
multiple of its half-order mass. Only one derivative of the multiplier
is used in that constant. -/
theorem Tests.poly (test : Tests i j U f E)
    (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map))
    (cu : Continuous U) (h : Square f) (en : 0 ≤ E)
    (cr : ContDiff ℝ 1 r) (pr : Periodic r) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ),
      response U f (r * (Complex.reCLM ∘ facePoly S a)) ^ 2 ≤ A * modeMass S a := by
  obtain ⟨C,pc,lift⟩ :=
    i.uniform_fourier_cutoff j.emb.periodicTorus.isCompact_range_torusMap.isClosed off
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,m⟩ := cp.exists_bound_of_continuousOn
    (cr.continuous.norm.add (cr.continuous_fderiv one_ne_zero).norm).continuousOn
  let δ := fun n : ℕ => 1 / ((n:ℝ) + 1)
  have lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose g d p close using fun n : ℕ =>
    approximate cr pr (δ n) (by unfold δ; positivity)
  have more {Z : Type} [NormedAddCommGroup Z] (a b : Z) :
      ‖b‖ ≤ ‖a‖ + ‖a - b‖ := by
    rw [norm_sub_rev]
    simpa using norm_add_le a (b-a)
  have bd (n : ℕ) (q) (hq : q ∈ angularCell) :
      ‖g n q‖ ≤ M + δ n ∧ ‖fderiv ℝ (g n) q‖ ≤ M + δ n := by
    have b : ‖r q‖ + ‖fderiv ℝ r q‖ ≤ M := (le_abs_self _).trans (m q hq)
    exact ⟨(more _ _).trans (add_le_add (le_trans
      (le_add_of_nonneg_right (norm_nonneg _)) b) (close n q).1),
      (more _ _).trans (add_le_add (le_trans
      (le_add_of_nonneg_left (norm_nonneg _)) b) (close n q).2)⟩
  refine ⟨E * (C * M^2),by positivity,?_⟩
  intro S a
  have dl (n : ℕ) : δ n ≤ 1 :=
    (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)
  have left := (response_limit h cu cr (facePoly_real_smooth S a)
    (fun n => (d n).of_le (by norm_num)) lim dl close).pow 2
  have right := (((((lim.const_add M).pow 2).const_mul C).const_mul E).mul_const
    (modeMass S a))
  rw [add_zero] at right
  apply le_of_tendsto_of_tendsto left right
  refine Eventually.of_forall fun n => ?_
  obtain ⟨u,du,ku,zero,eq,energy⟩ :=
    lift S a (g n) _ ((d n).of_le (by norm_num)) (p n) (bd n)
  have relation : u ∘ i.toTestFace.map = g n * (fun q => (facePoly S a q).re) := funext eq
  dsimp only
  rw [← relation,mul_assoc E]
  exact (test u du ku (fun _ => zero _ (mem_range_self _))).trans
    (mul_le_mul_of_nonneg_left energy en)

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow

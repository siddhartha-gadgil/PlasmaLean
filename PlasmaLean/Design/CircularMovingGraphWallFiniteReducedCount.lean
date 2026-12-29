/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionSpectrumExamples

/-! # Counting two-dimensional surface modes in a frequency ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Reduced

open Material WallVacuum FiniteLift

private theorem coord {m : ℤ} {K : ℝ} (h : |(m:ℝ)| ≤ K) :
    m ∈ Finset.Icc (-⌊K⌋) ⌊K⌋ := by
  rw [Finset.mem_Icc,neg_le,Int.le_floor,Int.le_floor,Int.cast_neg]
  exact ⟨(neg_le_abs _).trans h,(le_abs_self _).trans h⟩

private theorem count {K : ℝ} (p : 1 ≤ K) :
    ((Finset.Icc (-⌊K⌋) ⌊K⌋).card:ℝ) ≤ 3*K := by
  have a : 0 ≤ ⌊K⌋ := Int.floor_nonneg.mpr (zero_le_one.trans p)
  rw [Int.card_Icc,←Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le K]

theorem low_mass (S : Finset FaceMode) {K : ℝ} (p : 1 ≤ K)
    (h : ∀ k ∈ S, R k 0 ≤ K) :
    (∑ k ∈ S, R k 0) ≤ 9*K^3 := by
  let I := Finset.Icc (-⌊K⌋) ⌊K⌋
  have sub : S ⊆ I ×ˢ I := by
    intro k hk
    have t := h k hk
    simp only [R,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero] at t
    exact Finset.mem_product.mpr
      ⟨coord (by linarith [abs_nonneg (k.2:ℝ)]),coord (by linarith [abs_nonneg (k.1:ℝ)])⟩
  have b : (S.card:ℝ) ≤ (I.card:ℝ) * I.card := by
    have d := Finset.card_le_card sub
    rw [Finset.card_product] at d
    exact_mod_cast d
  have q : 0 ≤ K := zero_le_one.trans p
  have m := Finset.sum_le_card_nsmul S (fun k => R k 0) K h
  rw [nsmul_eq_mul] at m
  refine m.trans ((mul_le_mul_of_nonneg_right (b.trans (c := 3*K * (3*K)) ?_) q).trans_eq ?_)
  · exact mul_le_mul (count p) (count p) (by positivity) (by positivity)
  ring

end Reduced
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow

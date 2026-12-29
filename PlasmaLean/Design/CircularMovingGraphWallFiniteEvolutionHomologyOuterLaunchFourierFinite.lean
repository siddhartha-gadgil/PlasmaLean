/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFourierContinuity

/-! # Finite angular tests and approximation in weighted Fourier space -/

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

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip




namespace FourierTest

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : (Plane → ℝ) → E} {L : (Plane → ℝ) → ℝ}

theorem linear_sum (a : SmoothOrbit M L) (z : FaceMode → ℝ) (S : Finset FaceMode) :
    ContDiff ℝ 2 (∑ k ∈ S, z k • probe k) ∧
    Periodic (∑ k ∈ S, z k • probe k) ∧
    L (∑ k ∈ S, z k • probe k) = ∑ k ∈ S, z k * L (probe k) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    have p : Periodic (0 : Plane → ℝ) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    exact ⟨contDiff_const,p,by simpa using a.smul 0 _ contDiff_const p⟩
  | @insert k S hk ih =>
    rw [Finset.sum_insert hk,Finset.sum_insert hk]
    obtain ⟨ch,ph,eq⟩ := ih
    have c : ContDiff ℝ 2 (z k • probe k) := contDiff_const.smul (probe_smooth _)
    have p := per_smul (probe_periodic k) (z k)
    refine ⟨c.add ch,?_,?_⟩
    · constructor <;> intro x y <;> simp only [Pi.add_apply,p.first,p.second,ph.first,ph.second]
    rw [a.add _ _ c p ch ph,a.smul _ _ (probe_smooth k) (probe_periodic k),eq]

theorem polynomial (a : SmoothOrbit M L) {f : Plane → ℝ} (cf : Continuous f)
    (load : ∀ k, realLoad f k = L (probe k)) {S : Finset FaceMode}
    (sym : ∀ k ∈ S, -k ∈ S) (z : FaceMode → ℝ) : Represents L f (realPoly S z) := by
  have e : realPoly S z = ∑ k ∈ S, z k • probe k := by
    funext q
    simp only [realPoly_signed sym,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,probe]
  have u := linear_sum a z S
  rw [← e] at u
  unfold Represents
  rw [u.2.2,← cell_eq (v:=fun q => realPoly S z q * f q) (u.1.continuous.mul cf),
    realLoad_cell sym z cf]
  simp only [load]

def partialModes (x : ScalarModes) (n : ℕ) : ScalarModes :=
  ∑ k ∈ square n, lp.single (E := fun _ : FaceMode => ℝ) 2 k (x k)

theorem partial_tendsto (x : ScalarModes) :
    Tendsto (partialModes x) atTop (𝓝 x) := by
  have h := square_mono.tendsto_atTop_finset mem_square
  exact (lp.hasSum_single (by norm_num) x).comp h

theorem partial_eq (x : ScalarModes) (n : ℕ) :
    synthesis 6 (partialModes x n) =
      realPoly (square n) (amplitude 6 (partialModes x n)) := by
  have e (k : FaceMode) (p : k ∉ square n) : partialModes x n k = 0 := by
    simp only [partialModes,FunLike.coe_sum,Finset.sum_apply,lp.coeFn_single,Finset.sum_pi_single]
    simp [p]
  funext q
  unfold synthesis harmonicTerm
  rw [realPoly_apply,facePoly,tsum_eq_sum (s:=square n)]
  intro k hk
  have hn : -k ∉ square n := fun h => hk (by simpa using square_symm n _ h)
  simp [realCoeff_apply,amplitude,e _ hk,e _ hn]
  exact Or.inl rfl

end FourierTest

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

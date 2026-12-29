/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFourierSigned

/-! # Quantitative coefficient decay from one-dimensional translation orbits -/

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

theorem trig (w A B : ℝ) :
    iteratedDeriv 12 (fun t => A * cos (w*t) - B * sin (w*t)) 0 = A * w^12 := by
  have c : ContDiff ℝ (↑(12:ℕ)) (fun t => cos (w*t)) := by fun_prop
  have s : ContDiff ℝ (↑(12:ℕ)) (fun t => sin (w*t)) := by fun_prop
  change iteratedDeriv 12 ((fun t => A * cos (w*t)) - (fun t => B * sin (w*t))) 0 = _
  have dc : ContDiff ℝ (↑(12:ℕ)) cos := by fun_prop
  have ds : ContDiff ℝ (↑(12:ℕ)) sin := by fun_prop
  rw [iteratedDeriv_sub (contDiffAt_const.mul c.contDiffAt) (contDiffAt_const.mul s.contDiffAt),
    iteratedDeriv_const_mul A c.contDiffAt,iteratedDeriv_const_mul B s.contDiffAt,
    iteratedDeriv_comp_const_mul dc,iteratedDeriv_comp_const_mul ds]
  have a : iteratedDeriv 12 cos = (-1)^6 * cos := iteratedDeriv_even_cos 6
  have b : iteratedDeriv 12 sin = (-1)^6 * sin := iteratedDeriv_even_sin 6
  rw [a,b]
  norm_num

theorem test_bound (a : SmoothOrbit M L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h : Plane → ℝ, ContDiff ℝ 2 h → Periodic h →
      ∀ D : ℝ, 0 ≤ D → (∀ z, ‖h z‖ ≤ D ∧ ‖fderiv ℝ h z‖ ≤ D) → ‖L h‖ ≤ B * D := by
  obtain ⟨A,_,e⟩ := a.orbit 0
  obtain ⟨C,p,b⟩ := a.bound
  refine ⟨‖A 0‖ * C,by positivity,fun h c u D n v => ?_⟩
  have eq : L h = A 0 (M h) := by simpa using e.self_of_nhds _ c u
  rw [eq,mul_assoc]
  exact ((A 0).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (b _ c u D n v) (norm_nonneg _))

theorem probe_orbit (a : SmoothOrbit M L) (e : Plane) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k, |L (probe k)| * |angularRate k e|^12 ≤ D * R k 0 := by
  obtain ⟨A,reg,eq⟩ := a.orbit e
  obtain ⟨C,p,b⟩ := a.bound
  refine ⟨C * ‖signedPart‖ * ‖iteratedFDeriv ℝ 12 A 0‖,by positivity,fun k => ?_⟩
  let T := ContinuousLinearMap.apply ℝ ℝ (M (probe k))
  have z : (fun t => L (probe k) * cos (angularRate k e * t) -
      L (probe (-k)) * sin (angularRate k e * t)) =ᶠ[𝓝 (0:ℝ)] (⇑T ∘ A) := by
    filter_upwards [eq] with t h
    rw [← translate_test a]
    exact h _ (probe_smooth _) (probe_periodic _)
  have r := zero_lt_one.trans_le (one_le k 0)
  have m := b _ (probe_smooth k) (probe_periodic k) _ (by exact mul_nonneg (norm_nonneg _) r.le)
    (probe_bound k)
  have op : ‖T‖ ≤ ‖M (probe k)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun B => ?_)
    rw [mul_comm]
    exact B.le_opNorm _
  have h := T.norm_iteratedFDeriv_comp_left reg (show ↑(12:ℕ) ≤ (12:WithTop ℕ∞) by norm_num)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,← z.iteratedDeriv_eq 12,trig,Real.norm_eq_abs,
    abs_mul,abs_pow] at h
  exact h.trans ((mul_le_mul_of_nonneg_right (op.trans m) (norm_nonneg _)).trans_eq (by ring))

end FourierTest

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

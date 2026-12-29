/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchRow

/-! # Strict second-order lower bounds for freely evolving outer sheets -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


include u

/-- Every coefficient below the weighted squared launch velocity is
eventually a lower bound on the price per squared time. -/
theorem Extension.lower (a : Extension (core v.S v.w) W m.shell V R)
    (pm : 0 ≤ μ) (pq : q ≤ p) {B : ℝ} (r : B < LaunchTest.budget Ψ o V) :
    ∀ᶠ t in 𝓝 (0:ℝ), B * t^2 ≤ price v H W μ p q R t - price v H W μ p q R 0 := by
  obtain ⟨L,c⟩ := (compatible u).exists
  obtain ⟨N,_,sz⟩ := a.size
  have j : ∀ᶠ t in 𝓝 (0:ℝ), B < LaunchTest.budget Ψ o (average R t) -
      weight v W * (cubic L * N^3) * |t| :=
    ((budget_cont u.reg o a.regular).sub (continuous_const.mul continuous_id.abs).continuousAt).eventually
      (lt_mem_nhds (by simpa only [Pi.sub_apply,Pi.mul_apply,id,abs_zero,mul_zero,sub_zero,a.budget u] using r))
  have q₀ : ∀ᶠ t in 𝓝 (0:ℝ), N * |t| < 1 :=
    (continuous_const.mul continuous_id.abs).continuousAt.eventually (gt_mem_nhds (by norm_num))
  have h : ∀ᶠ t in 𝓝 (0:ℝ), 2*(2+L) * (N * |t|) < 1/4 :=
    (continuous_const.mul (continuous_const.mul continuous_id.abs)).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  filter_upwards [sz,j,q₀,h] with t b y f g
  obtain ⟨Y,e⟩ := a.realize u b
  have p₀ := Y.internal_nonneg (by norm_num) pm (sub_nonneg.mpr pq) (le_refl 0)
    (a.charts t).pos
  have l := summed u (a.test t) (a.smooth t) b (a.charts t).pos Y (by norm_num) c f.le g.le
  have n := (Y.estimate u (a.test t)).1
  have m := weightedRow_nonneg i (trace Ψ i (displacement R t))
  have z := mul_le_mul_of_nonneg_right y.le (sq_nonneg t)
  rw [sub_mul,← budget_eq Ψ o a.base,
    show weight v W * (cubic L * N^3) * |t| * t^2 =
      weight v W * (cubic L * (N * |t|)^3) by rw [← sq_abs t]; ring] at z
  unfold LaunchTest.budget at z
  linarith only [z,l,n,m,e,p₀]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

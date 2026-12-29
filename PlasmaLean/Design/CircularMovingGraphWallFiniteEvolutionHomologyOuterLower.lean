/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterPotential

/-! # Strict radial comparison bound for the minimum vacuum energy -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}


include u

theorem lower (a : Ray (core v.S v.w) W R V δ N) (pm : 0 < μ) (pq : q < p) :
    ∀ᶠ s in 𝓝 (0:ℝ), volume.real (core v.R v.z) * (μ*(p-q)) * s^2 ≤
      reduced v H W μ p q R s - reduced v H W μ p q R 0 := by
  obtain ⟨L,c⟩ := (compatible u).exists
  let A := volume.real (core v.R v.z) * (μ*(p-q))
  have b : 0 < A := mul_pos (volume_pos u) (mul_pos pm (sub_pos.mpr pq))
  have h : ∀ᶠ s in 𝓝 (0:ℝ), 2*(2+L) * (|s| * N) < 1/4 :=
    (continuous_const.mul (continuous_id.abs.mul continuous_const)).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  have j : ∀ᶠ s in 𝓝 (0:ℝ), weight v W * (cubic L * N^3) * |s| < A :=
    (continuous_const.mul continuous_id.abs).continuousAt.eventually
      (gt_mem_nhds (by simpa using b))
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr a.positive) a.positive,h,j] with s hs g k
  obtain ⟨y,d,e⟩ := realize u a hs
  obtain ⟨f,z,w⟩ := a.wall i o Ψ s
  have small : |s| * N ≤ 1 := (a.small _ hs).trans (by norm_num)
  have l := summed u w (a.regularity s) (a.size s) (a.charts _ hs).pos y (by norm_num)
    c small g.le
  have n := (y.estimate u w).1
  have m := add_nonneg (weightedRow_nonneg i f) (weightedRow_nonneg o z)
  have p₀ : weight v W * (cubic L * (|s| * N)^3) ≤ A * s^2 := by
    rw [show weight v W * (cubic L * (|s| * N)^3) =
      weight v W * (cubic L * N^3) * |s| * s^2 by rw [← sq_abs s]; ring]
    exact mul_le_mul_of_nonneg_right k.le (sq_nonneg _)
  have p₁ := mul_le_mul_of_nonneg_left (thermal_bound (a.scale _ hs)) b.le
  have p₂ := mul_nonneg b.le (sq_nonneg s)
  unfold A at *
  linarith only [d,e,l,n,m,p₀,p₁,p₂]

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

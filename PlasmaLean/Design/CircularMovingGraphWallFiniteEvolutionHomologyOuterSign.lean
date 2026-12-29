/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterRate

/-! # The reduced energy slope required by each admissible scale -/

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


/-- Both masses, the time interval, the exponent, the vacuum solution and
the material paths may vary with the scale. -/
def Admits (v : TraceVacuum l j A M G F) (H : Space → Space) (W : Set Space)
    (μ p q s : ℝ) :=
  ∃ (m : Paths) (I : Set ℝ) (t ρ σ γ : ℝ), t ∈ I ∧
    Solution v H W μ p q ρ σ γ m I ∧
    Collar (core v.R v.z) (core v.S v.w) W m t (1+s)

theorem slope_sign (pm : 0 ≤ μ) (pq : 0 ≤ q) (p : 0 < 1+s) (e : 0 ≤ γ)
    (D : Set Space) :
    s * (6 * volume.real D * (μ*q) * (1+s)^2 * (((1+s)⁻¹ ^ 3)^γ - 1)) ≤ 0 := by
  have z : 0 ≤ 6 * volume.real D * (μ*q) * (1+s)^2 := by positivity
  rw [mul_left_comm]
  refine mul_nonpos_of_nonneg_of_nonpos z ?_
  rcases le_total s 0 with n|n
  · apply mul_nonpos_of_nonpos_of_nonneg n
    apply sub_nonneg.mpr
    exact Real.one_le_rpow (one_le_pow₀ ((one_le_inv₀ p).mpr (by linarith))) e
  apply mul_nonpos_of_nonneg_of_nonpos n
  apply sub_nonpos.mpr
  exact Real.rpow_le_one (by positivity)
    (pow_le_one₀ (by positivity) ((inv_le_one₀ p).mpr (by linarith))) e

include u

theorem differentiable (a : Ray (core v.S v.w) W R V δ N) (hs : s ∈ Ioo (-δ) δ) :
    DifferentiableAt ℝ (reduced v H W μ p q R) s := by
  obtain ⟨_,_,_,_,_,d⟩ := Gap.harmonic_rate (outer_side u)
    (A := fun t => t • V) a.charts a.regular hs
  have r := inner_side v
  have w := middle_side u
  have h := a.motion (v:=v)
  have g : (1:ℝ) < 4/3 := by norm_num
  have c := ((rate_spatial r.cp r.md h.inner (h.corePos s hs) r.cont g μ p 0).hasDerivWithinAt.add
    (rate_spatial w.cp w.md h.shell (h.shellPos s hs) w.cont g μ q 0).hasDerivWithinAt).add d
  exact ((c.hasDerivAt (isOpen_Ioo.mem_nhds hs)).sub (((thermal_rate
    (a.scale _ hs)).const_mul (μ*q)).const_mul (volume.real (core v.S v.w)))).differentiableAt

theorem Admits.sign (pm : 0 ≤ μ) (pq : 0 ≤ q) (a : Ray (core v.S v.w) W R V δ N)
    (hs : s ∈ Ioo (-δ) δ) (d : Admits v H W μ p q s) :
    s * deriv (reduced v H W μ p q R) s ≤ 0 := by
  obtain ⟨m,I,t,ρ,σ,γ,ht,w,h⟩ := d
  obtain ⟨Y,b,y⟩ := w.equations _ ht
  rw [(rate u a hs h w.motion ht y b).deriv]
  exact slope_sign pm pq (a.scale _ hs) (zero_le_one.trans w.adiabatic.le) _

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

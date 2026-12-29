/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchBalance

/-! # Exact first derivative of the comparison energy near launch -/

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


variable (a : Extension (core v.S v.w) W m.shell V R)
    (w : Solution v H W μ p q ρ σ γ m I) (hn : IsPreconnected I) (z : 0 ∈ I)
include u a w hn z

theorem price_rate :
    ∀ᶠ t in 𝓝[I] 0, HasDerivAt (price v H W μ p q R)
      (2*t*work Ψ o v m R μ p q γ t) t := by
  have l := loads u w.motion w.launch a γ
  filter_upwards [a.work u w hn z,l.filter_mono nhdsWithin_le_nhds] with t b j
  obtain ⟨Y,e,k⟩ := b
  have c : ContDiff ℝ 1 (Material.velocity R t) :=
    (smooth_velocity a.regular).comp (contDiff_const.prodMk contDiff_id)
  have g := inner_side v
  have s := middle_side u
  have d := rate_piola g.cp g.md a.regular (a.oriented t _) g.cont (by norm_num :
    (1:ℝ) < 4/3) μ (p-q) 0
  have f := rate_piola s.cp s.md a.regular (a.oriented t _) s.cont (by norm_num :
    (1:ℝ) < 4/3) μ 0 0
  have y := (e.rate_spatial (outer_side u) (fun t _ => a.charts t) a.regular
    (mem_univ t)).hasDerivAt univ_mem
  have n := (moment_rate u a.regular (a.oriented t _) (contDiff_const (c:=(1:ℝ)))).const_mul
    (2*(μ*q))
  have r := ((d.add f).add y).sub n
  have h := sheet_factor u l.self_of_nhds j c.continuous
  have v₁ := trial_work g a.regular (a.oriented t _) a.base μ (p-q)
  have v₂ := trial_work s a.regular (a.oriented t _) a.base μ 0
  have i := static u w.launch.2.1 a.base c (a.wall t) γ
  rw [split u a γ j] at k
  unfold effort at k
  have ζ : (fun _ : Space => (1:ℝ)) • spatialVelocity R t = spatialVelocity R t := by
    ext1 x
    rw [Pi.smul_apply',one_smul]
  rw [ζ,k] at r
  convert r using 1
  · rfl
  unfold work normalWork
  linear_combination 2*v₁ + 2*v₂ + 2*h - 2*i

theorem price_bound (pm : 0 ≤ μ) (pq : q ≤ p) (n : I.Nontrivial) :
    budget Ψ o V ≤ work Ψ o v m R μ p q γ 0 :=
  coefficient hn z n (work_cont u w a) (price_rate u a w hn z)
    (fun _ r => a.lower u pm pq r)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

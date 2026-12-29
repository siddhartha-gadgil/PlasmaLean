/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchStraight

/-! # Every compactly supported launch satisfies instantaneous weak momentum -/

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


theorem instant_work (z : R 0 = Homeomorph.refl _) (e : Material.acceleration R 0 = 0)
    (B X : Space → Space) (μ p ρ γ : ℝ) :
    spatialWork B R μ p ρ γ 0 X = spatialWork B rest.inner μ p ρ γ 0 X := by
  have a : spatialAcceleration R 0 = 0 := by
    funext x
    rw [spatialAcceleration,e]
    rfl
  funext x
  rw [spatialWork,spatialWork,z,a,(Rest.stationary 0).2]
  rfl

include u

theorem instant (z : R 0 = Homeomorph.refl _) (e : Material.acceleration R 0 = 0)
    (ρ σ γ : ℝ) :
    Equations v H W μ p q ρ σ γ (Drift.paths R) 0 := by
  refine ⟨H+v.correction.Y,?_,?_⟩
  · simp only [Drift.paths,z]
    exact Rest.vacuum u
  intro X Z L h
  obtain ⟨a,b,c,m,n,l⟩ := h
  simp only [Drift.paths,z] at a b c m n
  simp only [Drift.paths,z,instant_work z e]
  exact Rest.momentum u ρ σ γ 0 X Z L ⟨a,b,c,m,n,l⟩

/-- At a single time the weak momentum equation allows arbitrary
wall-supported smooth common launch velocity. The kinematic equations
and the wall constraint can even be imposed on the full time axis. -/
theorem unrestricted (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ)
    (h : ContDiff ℝ 2 V) (k : HasCompactSupport V) (s : tsupport V ⊆ W) :
    ∃ R, MotionOn v W (Drift.paths R) univ ∧
      Solution v H W μ p q ρ σ γ (Drift.paths R) {0} ∧
      (∀ᶠ t in 𝓝 (0:ℝ), ∀ x, R t x = x + t • V x) ∧
      Material.velocity R 0 = V ∧ Material.acceleration R 0 = 0 := by
  obtain ⟨R,a,z,t,b,c⟩ := straight v h k s
  refine ⟨R,a,⟨?_,⟨z,z,z⟩,pr,ps,pg,?_⟩,t,b,c⟩
  · exact ⟨a.inner,a.shell,a.gap,fun t _ => a.corePos t (mem_univ _),
      fun t _ => a.shellPos t (mem_univ _),fun t _ => a.chart t (mem_univ _),
      fun t _ => a.coreImage t (mem_univ _),fun t _ => a.shellImage t (mem_univ _)⟩
  intro t ht
  rw [mem_singleton_iff.mp ht]
  exact instant u z c _ _ _

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

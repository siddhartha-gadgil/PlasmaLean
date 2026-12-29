/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAccelerationCone

/-! # Acceleration tests from instantaneous affine observability alone -/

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
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ} {T : ℝ → Plane → Space}


variable {d₀ : ℝ × Space}

theorem AccelerationCone.nonneg (e : AccelerationCone D d₀) : 0 ≤ d₀.1 := by
  rcases e with z|a
  · simp [z]
  exact a.1.le

theorem AccelerationCone.zero (e : AccelerationCone D d₀) (r : d₀.1 ≤ 0) : d₀ = 0 :=
  e.resolve_right (fun a => (not_lt_of_ge r) a.1)

include u

/-- Only the shapes at individual times are observed. The volume and
centroid recover a twice differentiable change and its acceleration
must belong to the supporting-plane cone. -/
theorem observed_cone (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (g : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ d, Observed v m t d) :
    let f := params (core v.S v.w) m.gap
    ContDiffAt ℝ 2 f 0 ∧ f 0 = 0 ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), ∀ d, Observed v m t d ↔ d = f t) ∧
    AccelerationCone (frontier (core v.S v.w)) (secondChange f) := by
  let f := params (core v.S v.w) m.gap
  have l : Shape v m 0 0 := by
    have e : Outer.Affine.move 0 = id := by ext1 y; simp [Outer.Affine.move]
    simp [Shape,a.launch.2.2,e]
  obtain ⟨z,c⟩ := Slip.recover u a.motion h l (by simp)
  have p : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ d, Observed v m t d → f t = d := by
    filter_upwards [r] with t ht d j
    obtain ⟨b,k⟩ := (observed u a.motion ht).mp j
    exact (Slip.recover u a.motion ht k b).1
  have y : ∀ᶠ t in 𝓝[>] (0:ℝ), Observed v m t (f t) := by
    filter_upwards [p,g] with t ht k
    obtain ⟨d,b⟩ := k
    rwa [ht d b]
  refine ⟨c,z,?_,affine_cone u a h r hm c z ?_⟩
  · filter_upwards [p,y] with t ht k d
    exact ⟨fun j => (ht d j).symm,fun l => l.symm ▸ k⟩
  filter_upwards [r,y] with t ht k
  exact ((observed u a.motion ht).mp k).2

/-- An observed translation has zero initial acceleration. There is no
assumption that the translating shape carries the particle labels. -/
theorem translation_second {b : ℝ → Space} (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (c : ContDiffAt ℝ 2 b 0) (z : b 0 = 0)
    (g : ∀ᶠ t in 𝓝[>] (0:ℝ), Shape v m t (0,b t)) :
    deriv (deriv b) 0 = 0 := by
  let f := fun t : ℝ => ((0:ℝ),b t)
  have j := affine_cone u a h r hm (f:=f) (contDiffAt_const.prodMk c) (Prod.ext rfl z) g
  have p : (secondChange f).1 ≤ 0 := by simp [secondChange,Slip.direction,Outer.Affine.speed,f]
  exact congrArg Prod.snd (j.zero p)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

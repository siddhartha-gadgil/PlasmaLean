/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAccelerationSphere

/-! # A rotating surface forces vanishing initial particle velocity at extreme radii -/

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


variable {c₀ : Space}

theorem centripetal (c : Regular R) (z : R 0 = Homeomorph.refl _)
    (b : ∀ᶠ t in 𝓝 (0:ℝ), ‖R t x-c₀‖ = ‖x-c₀‖) :
    ⟪x-c₀,acceleration R 0 x⟫ + ‖Material.velocity R 0 x‖^2 = 0 := by
  have y : ∀ᶠ t in 𝓝 (0:ℝ), ⟪R t x-c₀,Material.velocity R t x⟫ = 0 := by
    filter_upwards [eventually_eventually_nhds.mpr b] with t ht
    have l : HasDerivAt (fun s => ‖R s x-c₀‖^2) 0 t :=
      (hasDerivAt_const t (‖x-c₀‖^2)).congr_of_eventuallyEq
        (Eventually.mono ht fun s h => congrArg (fun q : ℝ => q^2) h)
    have j := (((rate_R c t x).sub_const c₀).norm_sq).unique l
    exact (mul_eq_zero.mp j).resolve_left (by norm_num)
  have k : HasDerivAt (fun t => ⟪R t x-c₀,Material.velocity R t x⟫) 0 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq y
  have i := (((rate_R c 0 x).sub_const c₀).inner ℝ (rate_velocity c 0 x)).unique k
  simpa [z,real_inner_self_eq_norm_sq] using i

include u

/-- Rotation about a fixed centre is one instance. No isometry
condition is needed away from the observed surface, nor do the labels
have to rotate with it. -/
theorem sphere_stationary (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (c : Regular R) (z : R 0 = Homeomorph.refl _) (g : SurfaceHistory v m R)
    (hx : x ∈ frontier (core v.S v.w))
    (s : ∀ y ∈ frontier (core v.S v.w), ‖y-c₀‖ ≤ ‖x-c₀‖)
    (b : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ frontier (core v.S v.w), ‖R t y-c₀‖ = ‖y-c₀‖) :
    Material.velocity m.shell 0 x = 0 := by
  have e := centripetal c z (b.mono fun _ j => j x hx)
  let n := fun t => R t x-c₀
  have l : n 0 = x-c₀ := by simp [n,z]
  have j := cap_test u a h r hm c z g hx (κ:=1/2)
    (n:=n) (n':=fun t => Material.velocity R t x)
    (fun t => (rate_R c t x).sub_const c₀) (rate_velocity c 0 x)
    (by rw [l]; exact fun y hy => sphere_plane (s y hy)) (by
      filter_upwards [b.filter_mono nhdsWithin_le_nhds] with t ht y hy
      apply sphere_cap (c₀:=c₀)
      rw [ht y hy,ht x hx]
      exact s y hy)
  have f := j.2
  rw [l,inner_sub_right,norm_sub_sq_real,real_inner_self_eq_norm_sq,
    real_inner_comm (Material.velocity m.shell 0 x) (Material.velocity R 0 x)] at f
  exact norm_eq_zero.mp (by nlinarith only [e,f])

theorem rotation_stagnation (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (c : Regular R) (z : R 0 = Homeomorph.refl _) (g : SurfaceHistory v m R)
    (b : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ frontier (core v.S v.w), ‖R t y-c₀‖ = ‖y-c₀‖) :
    ∃ x ∈ frontier (core v.S v.w), Material.velocity m.shell 0 x = 0 := by
  have k := v.dom.outer.periodicTorus.isCompact_range_torusMap
  obtain ⟨x,hx,s⟩ := k.exists_isMaxOn (range_nonempty _)
    ((continuous_id.sub (continuous_const (y:=c₀))).norm.continuousOn)
  rw [Faces.last u] at hx s
  exact ⟨x,hx,sphere_stationary u a h r hm c z g hx (fun _ hy => s hy) b⟩

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

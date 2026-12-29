/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAccelerationContact

/-! # The contact inequality from surface observations alone -/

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


/-- Image sets are enough. Particle labels in this description may
slip relative to either the material or the vacuum coordinates. -/
def SurfaceHistory (v : TraceVacuum l j A M G F) (m : Paths)
    (R : ℝ → Space ≃ₜ Space) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), m.gap t '' frontier (core v.S v.w) = R t '' frontier (core v.S v.w)

include u

theorem cap_test (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (c : Regular R) (z : R 0 = Homeomorph.refl _) (g : SurfaceHistory v m R)
    (hx : x ∈ frontier (core v.S v.w)) {n n' : ℝ → Space} {n₀ : Space} {κ : ℝ}
    (d : ∀ t, HasDerivAt n (n' t) t) (e : HasDerivAt n' n₀ 0)
    (s : ∀ y ∈ frontier (core v.S v.w), ⟪n 0,y - x⟫ ≤ 0)
    (p : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ frontier (core v.S v.w),
      cap (n t) κ (R t x) (R t y) ≤ 0) :
    let w := Material.velocity m.shell 0 x - Material.velocity R 0 x
    ⟪n 0,w⟫ = 0 ∧ 2 * ⟪n' 0,w⟫ + 2 * κ * ‖w‖^2 ≤ ⟪n 0,acceleration R 0 x⟫ := by
  have i : ∀ᶠ t in 𝓝[>] (0:ℝ), m.shell t '' frontier (core v.S v.w) =
      R t '' frontier (core v.S v.w) := by
    filter_upwards [g,r] with t ht j
    exact (shell_image v.dom.oi v.dom.oo v.nested (a.motion.shellImage t j)).trans ht
  have b : acceleration m.shell 0 x = 0 := by
    rw [← Faces.last u,← u.last] at hx
    obtain ⟨y,rfl⟩ := hx
    exact outer_acceleration u a h hm y
  have l : ∀ᶠ t in 𝓝[>] (0:ℝ), cap (n t) κ (R t x) (m.shell t x) ≤ 0 := by
    filter_upwards [i,p] with t ht q
    obtain ⟨y,hy,j⟩ := ht.subset (mem_image_of_mem (m.shell t) hx)
    rw [← j]
    exact q y hy
  have k : ∀ᶠ t in 𝓝[>] (0:ℝ), ⟪n 0,label m.shell R t x - x⟫ ≤ 0 := by
    filter_upwards [i] with t ht
    obtain ⟨y,hy,j⟩ := ht.symm.subset (mem_image_of_mem (R t) hx)
    rw [label,← j,Homeomorph.symm_apply_apply]
    exact s y hy
  obtain ⟨j,y⟩ := contact_rate a.motion.shell c a.launch.2.1 z d e l k
  rw [b,zero_sub,inner_neg_right,add_assoc] at y
  exact ⟨j,by linarith only [y]⟩

theorem plane_test (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (c : Regular R) (z : R 0 = Homeomorph.refl _) (g : SurfaceHistory v m R)
    (hx : x ∈ frontier (core v.S v.w)) {n : Space}
    (s : ∀ y ∈ frontier (core v.S v.w), ⟪n,y - x⟫ ≤ 0)
    (p : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ frontier (core v.S v.w), ⟪n,R t y - R t x⟫ ≤ 0) :
    0 ≤ ⟪n,acceleration R 0 x⟫ := by
  have b := cap_test u a h r hm c z g hx (κ:=0) (fun t => hasDerivAt_const t n)
    (hasDerivAt_const (0:ℝ) (0:Space)) s (by simpa [cap] using p)
  simpa using b.2

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

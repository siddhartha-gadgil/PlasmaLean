/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSymmetryMotion

/-! # Discrete hull symmetries force a pure initial translation with zero acceleration -/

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


open Symmetry Triple

theorem rigid_second {w : Space} (d : Regular R) (j : R 0 = Homeomorph.refl _)
    (b : ∀ᶠ t in 𝓝[>] (0:ℝ), Isometry (R t)) (g : ∀ x, Material.velocity R 0 x = w)
    (x y : Space) : ⟪x-y,acceleration R 0 x - acceleration R 0 y⟫ = 0 := by
  let f := fun t => ⟪R t x - R t y,Material.velocity R t x - Material.velocity R t y⟫
  have e : ∀ᶠ t in 𝓝[>] (0:ℝ), f t = 0 := by
    obtain ⟨s,p,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp b
    filter_upwards [Ioo_mem_nhdsGT p] with t ht
    have u : HasDerivAt (fun s => ‖R s x - R s y‖^2) 0 t := by
      apply (hasDerivAt_const t (‖x-y‖^2)).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz
      have i : Isometry (R z) := h hz
      rw [← dist_eq_norm,i.dist_eq,dist_eq_norm]
    exact (mul_eq_zero.mp (((rate_R d t x).sub (rate_R d t y)).norm_sq.unique u)).resolve_left
      (by norm_num)
  have l := ((rate_R d 0 x).sub (rate_R d 0 y)).inner ℝ
    ((rate_velocity d 0 x).sub (rate_velocity d 0 y))
  have u := right_zero (f:=f) l (by simp [f,g]) e
  simpa [g,j] using u

theorem rigid_pair {P : Space ≃ₜ Space} (h : Isometry P) (x y n : Space) :
    ⟪P n - P 0,P y - P x⟫ = ⟪n,y-x⟫ := by
  obtain ⟨L,d⟩ := Triple.orthogonal h
  rw [← d,← d,sub_zero,L.inner_map_map]

include u

theorem rigid_outgoing {w : Space} (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (d : Regular R) (z : R 0 = Homeomorph.refl _)
    (e : ∀ᶠ t in 𝓝[>] (0:ℝ), Isometry (R t)) (g : SurfaceHistory v m R)
    (k : ∀ x, Material.velocity R 0 x = w) :
    Outgoing (frontier (core v.S v.w)) (acceleration R 0) := by
  intro n
  obtain ⟨cp,j⟩ := compact_face u
  obtain ⟨x,hx,s⟩ := supports cp j n
  have v : ∀ y ∈ frontier (core v.S v.w), ⟪n,y-x⟫ ≤ 0 := fun y hy => by
    rw [inner_sub_right]
    exact sub_nonpos.mpr (s y hy)
  let N := fun t => R t n - R t 0
  let M := fun t => Material.velocity R t n - Material.velocity R t 0
  have n₀ : N 0 = n := by simp [N,z]
  have m₀ : M 0 = 0 := by simp [M,k]
  have l := cap_test (n:=N) (n':=M) (κ:=0) u a h r hm d z g hx
    (fun t => (rate_R d t n).sub (rate_R d t 0))
    ((rate_velocity d 0 n).sub (rate_velocity d 0 0)) (by rwa [n₀]) (by
      filter_upwards [e] with t ht y hy
      simpa only [cap,N,rigid_pair ht,zero_mul,add_zero] using v y hy)
  exact ⟨x,⟨hx,s⟩,by simpa only [n₀,m₀,inner_zero_left,mul_zero,zero_mul,add_zero] using l.2⟩

/-- At the level of observed shapes this allows translations at launch,
but no angular velocity, angular acceleration or centre acceleration.
It imposes no hypothesis on the material slip. -/
theorem discrete_rigid_jet (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (d : Regular R) (z : R 0 = Homeomorph.refl _)
    (e : ∀ᶠ t in 𝓝[>] (0:ℝ), Isometry (R t)) (g : SurfaceHistory v m R)
    (k : DiscreteHull (frontier (core v.S v.w))) :
    ∃ w, Covered (frontier (core v.S v.w)) (Material.velocity m.shell 0) w ∧
      (∀ x, Material.velocity R 0 x = w) ∧ acceleration R 0 = 0 := by
  obtain ⟨w,A,c,b,i,y,l⟩ := rigid_generator u a h r hm d z e g
  have q : ∀ x, Material.velocity R 0 x = w := by
    intro x
    rw [l x,k A c i y]
    simp
  exact ⟨w,b,q,outgoing_rigid_zero (compact_face u).1 k (rigid_second d z e q)
    (rigid_outgoing u a h r hm d z e g q)⟩

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

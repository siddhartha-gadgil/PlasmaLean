/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSymmetryGroup

/-! # Obstruction to angular velocity in an arbitrary rigid surface motion -/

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

/-- Absence of a nonzero infinitesimal rotation that preserves the
closed hull as a one-parameter family. Finite symmetries are allowed. -/
def DiscreteHull (D : Set Space) :=
  ∀ (A : Space →L[ℝ] Space) (c : Space), Skew A → Symmetry.Preserves D A c → A = 0

theorem residual_symmetry {w : Space}
    (k : IsCompact D) (b : Regular Q) (i : Q 0 = Homeomorph.refl _)
    (d : Regular R) (j : R 0 = Homeomorph.refl _)
    (e : ∀ᶠ t in 𝓝[>] (0:ℝ), Isometry (R t))
    (g : ∀ᶠ t in 𝓝[>] (0:ℝ), Q t '' D = R t '' D)
    (a : Covered D (Material.velocity Q 0) w) :
    ∃ (A : Space →L[ℝ] Space) (c : Space), Skew A ∧ Symmetry.Preserves D A c ∧
      ∀ x, Material.velocity R 0 x = A (x-c) + w := by
  obtain ⟨A,h,l⟩ := Symmetry.rigid_rate d j e
  have p := Symmetry.relative b i d j g a
  have u : Outgoing D (fun x => A x + (Material.velocity R 0 0 - w)) := by
    have z : (fun x => A x + (Material.velocity R 0 0 - w)) =
        fun x => Material.velocity R 0 x - w := by
      funext x
      rw [← add_sub_assoc,← l x]
    rw [z]
    exact p.outgoing
  obtain ⟨c,f,y⟩ := u.symmetry k h
  refine ⟨A,c,h,y,fun x => ?_⟩
  rw [l x,map_sub,f]
  abel

theorem outgoing_rigid_zero
    (k : IsCompact D) (s : DiscreteHull D)
    (h : ∀ x y, ⟪x-y,V x - V y⟫ = 0)
    (b : Outgoing D V) : V = 0 := by
  obtain ⟨A,i,l⟩ := skew_linear h
  have e : Outgoing D (fun x => A x + V 0) := by rwa [← funext l]
  obtain ⟨c,f,y⟩ := e.symmetry k i
  have j := s A c i y
  rw [j] at f
  change (0:Space) = -V 0 at f
  have z := neg_eq_zero.mp f.symm
  funext x
  rw [l x,j,z]
  simp

include u

/-- A direct restriction on the first jet of a time-dependent rigid
frame. The frame itself need not form a group. The exponential group
conclusion concerns the closed hull of the original surface. -/
theorem rigid_generator (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (d : Regular R) (z : R 0 = Homeomorph.refl _)
    (e : ∀ᶠ t in 𝓝[>] (0:ℝ), Isometry (R t)) (g : SurfaceHistory v m R) :
    ∃ (w : Space) (A : Space →L[ℝ] Space) (c : Space),
      Covered (frontier (core v.S v.w)) (Material.velocity m.shell 0) w ∧
      Skew A ∧ Symmetry.Preserves (frontier (core v.S v.w)) A c ∧
      ∀ x, Material.velocity R 0 x = A (x-c) + w := by
  have y : Rigid (frontier (core v.S v.w)) m.gap := by
    filter_upwards [e,g] with t ht k
    exact ⟨R t,ht,k⟩
  obtain ⟨w,l,_⟩ := outer_covered u a h r hm y
  have j : ∀ᶠ t in 𝓝[>] (0:ℝ), m.shell t '' frontier (core v.S v.w) =
      R t '' frontier (core v.S v.w) := by
    filter_upwards [g,r] with t ht k
    exact (shell_image v.dom.oi v.dom.oo v.nested (a.motion.shellImage t k)).trans ht
  obtain ⟨A,c,i,q,v⟩ := residual_symmetry (compact_face u).1 a.motion.shell a.launch.2.1 d z e j l
  exact ⟨w,A,c,l,i,q,v⟩

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

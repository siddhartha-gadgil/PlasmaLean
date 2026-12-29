/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchTripleSupport

/-! # Every supporting plane meets the same velocity level set -/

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

namespace Triple

open Envelope

variable {D : Set Space} {P : Space ≃ₜ Space} {Q : ℝ → Space ≃ₜ Space}
    {x y : Space} {v : Labels} {z : Probe} {t : ℝ}



def Covered (D : Set Space) (V : Space → Space) (w : Space) :=
  ∀ n, ∃ x, Supports D n x ∧ V x = w

/-- Every farthest point has the same velocity. The centre is arbitrary. -/
theorem Covered.farthest {V : Space → Space} {w c : Space} (b : Covered D V w)
    (hx : x ∈ D) (m : ∀ y ∈ D, ‖y-c‖ ≤ ‖x-c‖) : V x = w := by
  obtain ⟨y,⟨hy,s⟩,j⟩ := b (x-c)
  have a := sphere_cap (m y hy)
  rw [cap,inner_sub_right] at a
  have r : ‖y-x‖ = 0 := by nlinarith only [a,s x hx]
  rwa [← sub_eq_zero.mp (norm_eq_zero.mp r)]

theorem Rigid.covered (b : Rigid D Q) (e : Q 0 = Homeomorph.refl _)
    (k : IsCompact D) (j : D.Nonempty) (c : Regular Q)
    (a : EqOn (acceleration Q 0) 0 D) :
    ∃ w, Covered D (Material.velocity Q 0) w := by
  obtain ⟨x,hx,m⟩ := k.exists_isMaxOn j continuous_norm.continuousOn
  refine ⟨Material.velocity Q 0 x,fun n => ?_⟩
  obtain ⟨y,u,h,⟨hu,s⟩,p⟩ := b.pair e k j c a n x
  have q : ‖u-0‖ ≤ ‖x-0‖ := by simpa using (show ‖u‖ ≤ ‖x‖ from m hu)
  have g := sphere_cap q
  rw [cap,sub_zero,inner_sub_right] at g
  have r : ‖u-x‖ = 0 := by nlinarith only [g,s x hx]
  rw [sub_eq_zero.mp (norm_eq_zero.mp r)] at p
  exact ⟨y,h,p⟩

theorem Covered.unique {V : Space → Space} {w w' : Space}
    (b : Covered D V w) (b' : Covered D V w') (k : IsCompact D) : w = w' := by
  obtain ⟨x,hx,_⟩ := b 0
  obtain ⟨y,hy,m⟩ := k.exists_isMaxOn (show D.Nonempty from ⟨x,hx.1⟩)
    (continuous_id.sub (continuous_const (y:=x))).norm.continuousOn
  have r : ∀ z ∈ D, ‖z-x‖ ≤ ‖y-x‖ := fun z hz => m hz
  exact (b.farthest hy r).symm.trans (b'.farthest hy r)

theorem Covered.hull {V : Space → Space} {w : Space}
    (b : Covered D V w) :
    closure (convexHull ℝ (D ∩ {x | V x = w})) = closure (convexHull ℝ D) := by
  let E := D ∩ {x | V x = w}
  have s : D ⊆ closure (convexHull ℝ E) := by
    intro x hx
    by_contra h
    obtain ⟨g,a,m,l⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ E).closure isClosed_closure h
    obtain ⟨y,⟨hy,j⟩,q⟩ := b ((InnerProductSpace.toDual ℝ Space).symm g)
    have i := j x hx
    rw [InnerProductSpace.toDual_symm_apply,InnerProductSpace.toDual_symm_apply] at i
    exact not_le_of_gt ((m y (subset_closure (subset_convexHull ℝ E ⟨hy,q⟩))).trans l) i
  exact Subset.antisymm (closure_mono (convexHull_mono inter_subset_left))
    (closure_minimal (convexHull_min s (convex_convexHull ℝ E).closure) isClosed_closure)

end Triple

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

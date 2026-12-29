/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchOrbitWidth

/-! # Rigidity of the convex hull under affine groups of bounded width -/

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


theorem mem_hull (k : IsCompact D) (i : D.Nonempty) (R : ℝ → Space ≃ₜ Space) (t : ℝ)
    (x : Space) :
    x ∈ closure (convexHull ℝ (R t '' D)) ↔ ∀ n, ⟪n,x⟫ ≤ altitude D R n t := by
  constructor
  · intro h n
    let g := innerSL ℝ n
    have s : R t '' D ⊆ {w | g w ≤ altitude D R n t} := by
      rintro _ ⟨y,hy,rfl⟩
      exact le_altitude k hy R n t
    exact (closure_minimal (convexHull_min s
      (convex_halfSpace_le g.toLinearMap.isLinear (altitude D R n t)))
      (isClosed_le g.continuous continuous_const)) h
  intro h
  by_contra z
  obtain ⟨g,b,u,v⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (R t '' D)).closure isClosed_closure z
  let n := (InnerProductSpace.toDual ℝ Space).symm g
  obtain ⟨y,hy,e⟩ := altitude_max k i R n t
  have j := (h n).trans_eq e
  unfold n at j
  rw [InnerProductSpace.toDual_symm_apply,InnerProductSpace.toDual_symm_apply] at j
  exact not_lt_of_ge j ((u (R t y) (subset_closure
    (subset_convexHull ℝ _ (mem_image_of_mem (R t) hy)))).trans v)

def TranslatingHull (D : Set Space) (R : ℝ → Space ≃ₜ Space) (v : Space) :=
  ∀ t, closure (convexHull ℝ (R t '' D)) =
    (fun x => x + t • v) '' closure (convexHull ℝ D)

theorem hull_translate {w : Space} (k : IsCompact D) (i : D.Nonempty)
    (z : R 0 = Homeomorph.refl _)
    (h : ∀ n t, altitude D R n t = altitude D R n 0 + t * ⟪n,w⟫) :
    TranslatingHull D R w := by
  have r (x : Space) := mem_hull k i R 0 x
  have eq : R 0 '' D = D := by simp [z]
  intro t
  ext x
  rw [mem_hull k i]
  constructor
  · intro b
    refine ⟨x - t • w,?_,sub_add_cancel _ _⟩
    rw [← eq]
    apply (r _).mpr
    intro n
    have y := b n
    rw [h _ t] at y
    rw [inner_sub_right,real_inner_smul_right]
    linarith only [y]
  rintro ⟨y,hy,rfl⟩ n
  have q := (r y).mp (by rwa [eq]) n
  rw [h _ t,inner_add_right,real_inner_smul_right]
  exact add_le_add_left q _

theorem bounded_height (k : IsCompact D) (i : D.Nonempty)
    (b : ∃ B, ∀ t, ∀ x ∈ D, ‖R t x‖ ≤ B) (n : Space) :
    ∃ C, ∀ t, altitude D R n t ≤ C := by
  obtain ⟨B,h⟩ := b
  refine ⟨‖n‖ * B,fun t => altitude_le k i n ?_⟩
  intro x hx
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (h t x hx) (norm_nonneg _)))

include u

/-- The material system is only assumed to match the group orbit on a
short forward interval. The conclusion describes the entire orbit of
the proposed group, with no continuation of the plasma assumed. -/
theorem orbit_translate (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (c : AffineGroup R) (g : SurfaceHistory v m R)
    (b : Widths (frontier (core v.S v.w)) R) :
    ∃ w, TranslatingHull (frontier (core v.S v.w)) R w := by
  have y := orbit_line u a h r hm c g b
  obtain ⟨w,e⟩ := y.vector
  exact ⟨w,hull_translate y.compact y.exists_point c.zero e⟩

theorem orbit_fixed (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (c : AffineGroup R) (g : SurfaceHistory v m R)
    (b : ∃ B, ∀ t, ∀ x ∈ frontier (core v.S v.w), ‖R t x‖ ≤ B) (t : ℝ) :
    closure (convexHull ℝ (R t '' frontier (core v.S v.w))) =
      closure (convexHull ℝ (frontier (core v.S v.w))) := by
  obtain ⟨k,i⟩ := compact_face u
  have l := hull_translate (R:=R) (w:=0) k i c.zero (by
    intro n s
    obtain ⟨C,d⟩ := bounded_height k i b n
    simpa using (orbit_chords u a h r hm c g n).constant d s 0)
  have e : (fun x : Space => x + t • (0:Space)) = id := by funext x; simp
  simpa only [e,image_id] using l t

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

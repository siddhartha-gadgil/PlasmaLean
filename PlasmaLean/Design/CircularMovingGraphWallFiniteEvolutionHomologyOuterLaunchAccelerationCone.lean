/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAccelerationFrame

/-! # Exact cone of affine accelerations allowed by all supporting planes -/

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


variable {d₀ : ℝ × Space} {S z : ℝ → ℝ → ℝ}

/-- Every supporting plane must have nonnegative outward acceleration. -/
def Outward (Γ : Set Space) (d : ℝ × Space) :=
  ∀ x ∈ Γ, ∀ n : Space, (∀ y ∈ Γ, ⟪n,y - x⟫ ≤ 0) → 0 ≤ ⟪n,Outer.Affine.change d x⟫

/-- A positive radial acceleration about some point in the closed
convex hull, or zero. These are precisely the supporting-plane tests.
Sufficiency for material dynamics would require more. -/
def AccelerationCone (Γ : Set Space) (d : ℝ × Space) :=
  d = 0 ∨ 0 < d.1 ∧ ∃ y ∈ closure (convexHull ℝ Γ), d.2 = -(d.1 • y)

theorem Outward.maximize (e : Outward D d₀) (k : IsCompact D) (b : D.Nonempty) (n : Space) :
    ∃ x ∈ D, (∀ y ∈ D, ⟪n,y⟫ ≤ ⟪n,x⟫) ∧ 0 ≤ ⟪n,Outer.Affine.change d₀ x⟫ := by
  obtain ⟨x,hx,s⟩ := k.exists_isMaxOn b (innerSL ℝ n).continuous.continuousOn
  exact ⟨x,hx,fun _ hy => s hy,e x hx n fun y hy => by
    rw [inner_sub_right]
    exact sub_nonpos.mpr (s hy)⟩

theorem Outward.stationary (e : Outward D d₀) (k : IsCompact D) (r : d₀.1 ≤ 0) :
    EqOn (Outer.Affine.change d₀) 0 D := by
  intro x hx
  let n := -Outer.Affine.change d₀ x
  obtain ⟨y,_,m,a⟩ := e.maximize k ⟨x,hx⟩ n
  have b : 0 ≤ ⟪n,Outer.Affine.change d₀ x⟫ := by
    rw [Outer.Affine.change,inner_add_right,real_inner_smul_right] at a ⊢
    exact a.trans (add_le_add_left (mul_le_mul_of_nonpos_left (m x hx) r) _)
  unfold n at b
  rw [inner_neg_left,real_inner_self_eq_norm_sq] at b
  exact norm_eq_zero.mp (by nlinarith only [b])

theorem Outward.centre (e : Outward D d₀) (k : IsCompact D)
    (b : D.Nonempty) (r : 0 < d₀.1) :
    ∃ y ∈ closure (convexHull ℝ D), d₀.2 = -(d₀.1 • y) := by
  let y := d₀.1⁻¹ • (-d₀.2)
  have a : d₀.2 = -(d₀.1 • y) := by simp [y,smul_inv_smul₀ r.ne']
  refine ⟨y,?_,a⟩
  by_contra u
  obtain ⟨g,t,h,l⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ D).closure isClosed_closure u
  obtain ⟨x,hx,_,j⟩ := e.maximize k b ((InnerProductSpace.toDual ℝ Space).symm g)
  rw [Outer.Affine.change,a,← sub_eq_add_neg,← smul_sub,real_inner_smul_right,
    inner_sub_right,InnerProductSpace.toDual_symm_apply,InnerProductSpace.toDual_symm_apply] at j
  exact (not_lt_of_ge j) (mul_neg_of_pos_of_neg r
    (sub_neg.mpr ((h x (subset_closure (subset_convexHull ℝ D hx))).trans l)))

theorem AccelerationCone.outward (e : AccelerationCone D d₀) : Outward D d₀ := by
  intro x _ n h
  rcases e with z|⟨r,y,hy,a⟩
  · simp [z,Outer.Affine.change]
  let g := innerSL ℝ n
  have s : D ⊆ {w | g w ≤ g x} := fun z hz =>
    sub_nonpos.mp (by change ⟪n,z⟫ - ⟪n,x⟫ ≤ 0; rw [← inner_sub_right]; exact h z hz)
  have b := (closure_minimal (convexHull_min s
     (convex_halfSpace_le g.toLinearMap.isLinear (g x)))
      (isClosed_le g.continuous continuous_const)) hy
  rw [Outer.Affine.change,a,← sub_eq_add_neg,← smul_sub,real_inner_smul_right,inner_sub_right]
  exact mul_nonneg r.le (sub_nonneg.mpr b)

theorem outward_iff (h : EmbeddedTorus S z) :
    Outward (range (Forms.torusMap S z)) d₀ ↔
      AccelerationCone (range (Forms.torusMap S z)) d₀ := by
  refine ⟨fun e => ?_,AccelerationCone.outward⟩
  have k := h.periodicTorus.isCompact_range_torusMap
  rcases le_or_gt d₀.1 0 with r|r
  · exact Or.inl (Outer.Affine.zero_of_tangent h (fun x => ⟨0,by
      rw [map_zero,e.stationary k r (mem_range_self x)]
      rfl⟩))
  exact Or.inr ⟨r,e.centre k (range_nonempty _) r⟩

include u in
theorem affine_cone (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (c : ContDiffAt ℝ 2 f 0) (z : f 0 = 0)
    (g : ∀ᶠ t in 𝓝[>] (0:ℝ), Shape v m t (f t)) :
    AccelerationCone (frontier (core v.S v.w)) (secondChange f) := by
  rw [← Faces.last u,← outward_iff v.dom.outer,Faces.last u]
  exact fun _ hx _ s => affine_plane u a h r hm c z g hx s

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

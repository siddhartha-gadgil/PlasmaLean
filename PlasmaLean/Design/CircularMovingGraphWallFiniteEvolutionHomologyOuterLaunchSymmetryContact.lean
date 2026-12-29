/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchTripleBoundary

/-! # Rigid generators relative to the common supporting velocity -/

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

namespace Symmetry

open Triple
open scoped InnerProductSpace

variable {D : Set Space} {Q R : ℝ → Space ≃ₜ Space}
    {x y w n c : Space} {t s : ℝ} {A : Space →L[ℝ] Space} {V : Space → Space}


/-- At least one point of contact with each support plane has vanishing
normal velocity. The quantifier allows faces of positive dimension. -/
def Contact (D : Set Space) (V : Space → Space) :=
  ∀ n, ∃ x, Supports D n x ∧ ⟪n,V x⟫ = 0

theorem same_rate (b : Regular Q) (i : Q 0 = Homeomorph.refl _)
    (d : Regular R) (j : R 0 = Homeomorph.refl _)
    (g : ∀ᶠ t in 𝓝[>] (0:ℝ), Q t '' D = R t '' D)
    (h : Supports D n x) :
    ⟪n,Material.velocity Q 0 x⟫ = ⟪n,Material.velocity R 0 x⟫ := by
  have one {P L : ℝ → Space ≃ₜ Space} (p : Regular P) (z : P 0 = Homeomorph.refl _)
      (l : Regular L) (a : L 0 = Homeomorph.refl _)
      (e : ∀ᶠ t in 𝓝[>] (0:ℝ), P t '' D = L t '' D) :
      ⟪n,Material.velocity P 0 x⟫ ≤ ⟪n,Material.velocity L 0 x⟫ := by
    rw [← sub_nonpos,← inner_sub_right]
    apply sign_right (dot_rate n (label_rate l p a z x))
    filter_upwards [e] with t ht
    obtain ⟨y,hy,k⟩ := ht.subset (mem_image_of_mem (P t) h.1)
    rw [zero_label a z,label,← k,Homeomorph.symm_apply_apply]
    exact h.2 y hy
  exact le_antisymm (one b i d j g) (one d j b i (g.mono fun _ e => e.symm))

theorem relative (b : Regular Q) (i : Q 0 = Homeomorph.refl _)
    (d : Regular R) (j : R 0 = Homeomorph.refl _)
    (g : ∀ᶠ t in 𝓝[>] (0:ℝ), Q t '' D = R t '' D)
    (a : Covered D (Material.velocity Q 0) w) :
    Contact D (fun x => Material.velocity R 0 x - w) := by
  intro n
  obtain ⟨x,hx,e⟩ := a n
  exact ⟨x,hx,by rw [inner_sub_right,← same_rate b i d j g hx,e,sub_self]⟩

/-- The centre is forced by contact, including for a proposed screw.
The residual motion after subtracting the common velocity cannot carry
a translation parallel to a rotation axis. -/
theorem Contact.centre {b : Space}
    (h : Contact D (fun x => A x + b)) :
    ∃ c, A c = -b := by
  let E := LinearMap.range A.toLinearMap
  suffices -b ∈ E from this
  rw [← Submodule.orthogonal_orthogonal E,Submodule.mem_orthogonal]
  intro n hn
  obtain ⟨x,_,j⟩ := h n
  have k := (Submodule.mem_orthogonal' E n).mp hn (A x) ⟨x,rfl⟩
  rw [inner_add_right,k,zero_add] at j
  rw [inner_neg_right,j,neg_zero]

def Skew (A : Space →L[ℝ] Space) := ∀ x y, ⟪x,A y⟫ + ⟪y,A x⟫ = 0

theorem skew_linear
    (h : ∀ x y, ⟪x-y,V x - V y⟫ = 0) :
    ∃ A : Space →L[ℝ] Space, Skew A ∧ ∀ x, V x = A x + V 0 := by
  let L := fun x => V x - V 0
  have i (x y : Space) : ⟪x,L y⟫ = -⟪y,L x⟫ := by
    have d := h x y
    have e := h x 0
    have m := h y 0
    simp only [sub_zero,inner_sub_left,inner_sub_right] at d e m
    simp only [L,inner_sub_right]
    linarith only [d,e,m]
  have a (x y : Space) : L (x+y) = L x + L y := by
    apply ext_inner_left ℝ
    intro n
    rw [i n,inner_add_right,i n,i n,inner_add_left,neg_add]
  have m (t : ℝ) (x : Space) : L (t • x) = t • L x := by
    apply ext_inner_left ℝ
    intro n
    rw [i n,real_inner_smul_left,real_inner_smul_right,i n,mul_neg]
  let P : Space →ₗ[ℝ] Space := ⟨⟨L,a⟩,m⟩
  exact ⟨P.toContinuousLinearMap,fun x y => (by
      change ⟪x,L y⟫ + ⟪y,L x⟫ = 0
      rw [i x y,neg_add_cancel]),
    fun x => (sub_add_cancel (V x) (V 0)).symm⟩

theorem rigid_rate (d : Regular R) (j : R 0 = Homeomorph.refl _)
    (b : ∀ᶠ t in 𝓝[>] (0:ℝ), Isometry (R t)) :
    ∃ A : Space →L[ℝ] Space, Skew A ∧
      ∀ x, Material.velocity R 0 x = A x + Material.velocity R 0 0 := by
  apply skew_linear
  intro x y
  let f := fun t => ‖R t x - R t y‖^2 - ‖x-y‖^2
  have l := (((rate_R d 0 x).sub (rate_R d 0 y)).norm_sq).sub_const (‖x-y‖^2)
  have e : ∀ᶠ t in 𝓝[>] (0:ℝ), f t = 0 := by
    filter_upwards [b] with t ht
    unfold f
    rw [← dist_eq_norm,ht.dist_eq,dist_eq_norm,sub_self]
  have u := right_zero (f:=f) l (by simp [f,j]) e
  simpa [j] using u

end Symmetry

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

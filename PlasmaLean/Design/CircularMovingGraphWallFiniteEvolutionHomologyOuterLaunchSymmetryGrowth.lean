/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSymmetryContact

/-! # Infinitesimal support inequalities imply actual monotonicity -/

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


/-- It suffices that each supporting plane touches at one point with
nonnegative projected velocity. -/
def Outgoing (D : Set Space) (V : Space → Space) :=
  ∀ n, ∃ x, Supports D n x ∧ 0 ≤ ⟪n,V x⟫

theorem Contact.outgoing (h : Contact D V) : Outgoing D V := by
  intro n
  obtain ⟨x,g,k⟩ := h n
  exact ⟨x,g,k.ge⟩

theorem Outgoing.centre {b : Space}
    (h : Outgoing D (fun x => A x + b)) :
    ∃ c, A c = -b := by
  let E := LinearMap.range A.toLinearMap
  suffices -b ∈ E from this
  rw [← Submodule.orthogonal_orthogonal E,Submodule.mem_orthogonal]
  intro n hn
  obtain ⟨x,_,j⟩ := h n
  obtain ⟨y,_,l⟩ := h (-n)
  have k (z) := (Submodule.mem_orthogonal' E n).mp hn (A z) ⟨z,rfl⟩
  rw [inner_add_right,k x,zero_add] at j
  rw [inner_neg_left,inner_add_right,k y,zero_add] at l
  rw [inner_neg_right]
  exact le_antisymm (neg_nonpos.mpr j) l

theorem monotone_support {F : ℝ → ℝ} (c : Continuous F)
    (p : ∀ t, ∃ g : ℝ → ℝ, ∃ d, 0 ≤ d ∧ HasDerivAt g d t ∧ g t = F t ∧ ∀ s, g s ≤ F s) :
    Monotone F := by
  intro a b h
  by_contra! j
  have i := h.lt_of_ne (by rintro rfl; exact lt_irrefl _ j)
  let δ := (F a - F b) / (2 * (b-a))
  have r : 0 < δ := div_pos (sub_pos.mpr j) (mul_pos (by norm_num) (sub_pos.mpr i))
  have l : δ * (2 * (b-a)) = F a - F b :=
    div_mul_cancel₀ _ (mul_pos (by norm_num) (sub_pos.mpr i)).ne'
  let H := fun x => F x + δ*x
  have y : Continuous H := c.add (continuous_const.mul continuous_id)
  obtain ⟨t,ht,e⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h) y.continuousOn
  have m : t < b := ht.2.lt_of_ne (by
    rintro rfl
    have v : F a + δ*a ≤ F t + δ*t := e (left_mem_Icc.mpr h)
    linarith only [j,l,v])
  obtain ⟨g,d,d₀,k,z,v⟩ := p t
  have f : HasDerivAt (fun s => g (t+s) + δ * (t+s)) (d+δ) 0 := by
    apply HasDerivAt.comp_const_add (f:=fun s => g s + δ*s) t 0
    rw [add_zero]
    simpa using! k.add ((hasDerivAt_id' _).const_mul δ)
  apply (not_le_of_gt (add_pos_of_nonneg_of_pos d₀ r))
  apply sign_right f
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr m)] with s hs
  rw [add_zero,z]
  exact (add_le_add_left (v (t+s)) _).trans (e (show t+s ∈ Icc a b from
    ⟨ht.1.trans (le_add_of_nonneg_right hs.1.le),by linarith only [hs.2]⟩))

end Symmetry

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

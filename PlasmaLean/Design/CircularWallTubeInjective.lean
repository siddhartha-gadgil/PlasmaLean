/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallUniformSeparation
public import PlasmaLean.Design.CircularWallTubeLocal
public import PlasmaLean.Design.CircularWallNormalRegular

/-! # A two-sided embedded normal collar on every curved face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

def angularOpen : Set Plane := Ioo (0:ℝ) (2*π) ×ˢ Ioo (0:ℝ) (2*π)

theorem angle_unique {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) (2*π)) (hy : y ∈ Ioo (0:ℝ) (2*π))
    {n : ℤ} (eq : y = x + 2*π*n) : x = y := by
  have p : 0 < 2*π := by positivity
  have a : (-1:ℝ) < n := by
    apply (mul_lt_mul_iff_right₀ p).mp
    linarith [hx.2,hy.1]
  have b : (n:ℝ) < 1 := by
    apply (mul_lt_mul_iff_right₀ p).mp
    linarith [hx.1,hy.2]
  norm_cast at a b
  rw [show n = 0 by omega] at eq
  simpa using eq.symm

namespace CurvedFace
variable (i : CurvedFace)

theorem separated : ∃ δ : ℝ, 0 < δ ∧ ∀ r s : ℝ, |r| < δ → |s| < δ →
    ∀ q ∈ angularCell, ∀ p ∈ angularCell, i.tube (r,q) = i.tube (s,p) →
      r = s ∧ i.toTestFace.map q = i.toTestFace.map p := by
  have zero (q) : i.tube (0,q) = i.toTestFace.map q := by simp [tube,ray]
  have shift (q p) (h : i.tube (0,q) = i.tube (0,p)) :
      ∃ d : Plane, q+d=p ∧ ∀ t z, i.tube (t,z+d) = i.tube (t,z) := by
    rw [zero,zero] at h
    obtain ⟨m,n,e⟩ := i.emb.injective q p h
    let d : Plane := (2*π*m,2*π*n)
    have per (z) : i.toTestFace.map (z+d) = i.toTestFace.map z :=
      periodic_add_int i.emb.periodicTorus.torusMap_add_θ i.emb.periodicTorus.torusMap_add_φ z m n
    refine ⟨d,e.symm,?_⟩
    intro t z
    simp only [tube,ray,per,i.per d per]
  simpa only [zero] using uniform_separation (i.tube_analytic i.normal_analytic).continuous
    (i.tube_local i.normal_analytic) shift

theorem tube_injective :
    ∃ δ : ℝ, 0 < δ ∧ InjOn i.tube (Ioo (-δ) δ ×ˢ angularOpen) := by
  obtain ⟨δ,pδ,sep⟩ := i.separated
  have sub : angularOpen ⊆ angularCell := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  refine ⟨δ,pδ,?_⟩
  rintro ⟨r,q⟩ hr ⟨s,p⟩ hs eq
  obtain ⟨e,h⟩ := sep r s (abs_lt.mpr hr.1) (abs_lt.mpr hs.1) q (sub hr.2) p (sub hs.2) eq
  obtain ⟨m,n,mn⟩ := i.emb.injective q p h
  exact Prod.ext e (Prod.ext (angle_unique hr.2.1 hs.2.1 (n := m) (congrArg Prod.fst mn))
    (angle_unique hr.2.2 hs.2.2 (n := n) (congrArg Prod.snd mn)))

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow

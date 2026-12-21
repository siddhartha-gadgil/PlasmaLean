/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistComplex

/-! # A uniform inner band mapped into the domain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

open MeasureTheory

theorem safe_band {T : Plane → Plane} {f : ℝ → ℝ} {r : ℝ} (cf : Continuous f)
    (pf : Function.Periodic f (2*π)) (pr : 0 < r)
    (d : ∀ q, T (q+((2*π,0):Plane)) = T q + ((2*π,0):Plane))
    (a : ContinuousOn T (band f r)) (inv : ∀ t, (T (t,f t)).2 = f (T (t,f t)).1) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ MapsTo T (band f s) (band f r) := by
  let S := band f r ∩ T ⁻¹' band f r
  have op := band_open cf r
  have os : IsOpen S := a.isOpen_inter_preimage op op
  have mem (t : ℝ) : (t,f t) ∈ copies S := by
    have h : (t,f t) ∈ S := by
      refine ⟨by simpa [band] using pr,?_⟩
      change |(T (t,f t)).2 - f (T (t,f t)).1| < r
      rwa [inv,sub_self,abs_zero]
    exact ⟨_,h,0,by simp⟩
  obtain ⟨s,ps,sub⟩ := band_subset os cf pf mem
  refine ⟨min s r,lt_min ps pr,min_le_right _ _,?_⟩
  have tr : Function.Periodic (fun y => T y-y) ((2*π,0):Plane) := by
    intro y
    simp only [d,add_sub_add_right_eq_sub]
  have pb : Function.Periodic (fun y => y ∈ band f r) ((2*π,0):Plane) := by
    intro y
    simp [band,pf y.1]
  intro y hy
  change |y.2 - f y.1| < min s r at hy
  obtain ⟨x,hx,k,rfl⟩ := sub (show y ∈ band f s from (lt_min_iff.mp hy).1)
  have eq : T (x+k • ((2*π,0):Plane)) = T x+k • ((2*π,0):Plane) :=
    sub_left_inj.mp (by rw [add_sub_add_right_eq_sub]; exact tr.zsmul k x)
  rw [eq]
  exact (pb.zsmul k (T x)).mpr hx.2

end PlasmaLean.Circular.Construction.Flow.Persist

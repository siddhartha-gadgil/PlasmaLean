/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallOpenSlab
public import PlasmaLean.Design.CircularWallRadialExact

/-! # Angular periods of a primitive on the open shell slab -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


theorem slab_periods {d : ℝ} (pd : 0 < d) {A : BoxForm} (ang : Angles A)
    {f : BoxPoint → ℝ} (df : ∀ p ∈ slab d, HasFDerivAt f (A p) p) :
    ∃ b c : ℝ, ∀ p ∈ slab d, f (p.1,p.2.1+2*π,p.2.2) = f p + b*(2*π) ∧
      f (p.1,p.2.1,p.2.2+2*π) = f p + c*(2*π) := by
  have z : (0 : BoxPoint) ∈ slab d :=
    ⟨⟨neg_lt_zero.mpr pd,add_pos one_pos pd⟩,trivial⟩
  have inc (v : BoxPoint) (hv : v.1 = 0) (per : ∀ p, A (p+v) = A p) :
      ∃ b : ℝ, ∀ p ∈ slab d, f (p+v) = f p + b*(2*π) := by
    have dd (p) (hp : p ∈ slab d) :
        HasFDerivAt (fun q => f (q+v) - f q) (0 : BoxPoint →L[ℝ] ℝ) p := by
      have h : HasFDerivAt (fun q => f (q+v)) (A (p+v)) p :=
        (hasFDerivAt_comp_add_right v).2 (df _ (by simpa [slab,hv] using hp))
      rw [per] at h
      simpa only [sub_self,Pi.sub_def] using h.sub (df _ hp)
    refine ⟨(f (0+v)-f 0)/(2*π),fun p hp => ?_⟩
    have eq := (convex_slab d).is_const_of_fderivWithin_eq_zero
      (fun x hx => (dd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [fderivWithin_of_isOpen (isOpen_slab d) hx,(dd x hx).fderiv]) hp z
    rw [div_mul_cancel₀ _ two_pi_pos.ne',← eq,add_sub_cancel]
  obtain ⟨b,hb⟩ := inc (0,2*π,0) rfl (by
    rintro ⟨r,x,y⟩
    simpa using ang.1 r x y)
  obtain ⟨c,hc⟩ := inc (0,0,2*π) rfl (by
    rintro ⟨r,x,y⟩
    simpa using ang.2 r x y)
  refine ⟨b,c,?_⟩
  rintro ⟨r,x,y⟩ hp
  simpa using And.intro (hb _ hp) (hc _ hp)

end PlasmaLean.Circular.Construction.Flow.Persist

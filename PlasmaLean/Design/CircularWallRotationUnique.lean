/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSolve

/-! # Uniqueness for a pinned rotation-invariant strip function -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory



theorem rotation_unique {b Ω : ℝ} {f : ℂ → ℂ} (pb : 0 < b)
    (irr : Irrational (Ω/(2*π))) (hol : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ f z)
    (per : ∀ z : ℂ, f (z+2*π) = f z) (pin : f 0 = 0)
    (shift : ∀ z : ℂ, |z.im| < b → f (z+Ω) = f z) :
    ∀ z : ℂ, |z.im| < b → f z = 0 := by
  let _ : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  have hd : DenseRange (fun n : ℕ => n • (Ω : AddCircle (2*π))) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr irr)
  let g := fun t : ℝ => f t
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t =>
    (hol t (by simp [pb])).continuousAt.comp Complex.continuous_ofReal.continuousAt
  have pg : Function.Periodic g (2*π) := fun t => by simpa [g] using per t
  have zero (n : ℕ) : g (n • Ω) = 0 := by
    induction n with
    | zero => simpa [g] using pin
    | succ n ih =>
      rw [succ_nsmul]
      exact (show g (n • Ω + Ω) = g (n • Ω) by
        unfold g
        rw [Complex.ofReal_add, shift _ (by simp [pb])]).trans ih
  have re (t : ℝ) : g t = 0 := by
    by_contra h
    have op : IsOpen ((fun v : ℝ => (v : AddCircle (2*π))) '' {v | g v ≠ 0}) :=
      QuotientAddGroup.isOpenMap_coe _ (isOpen_ne_fun cg continuous_const)
    obtain ⟨n,v,hv,e⟩ := hd.exists_mem_open op ⟨_,t,h,rfl⟩
    change (v : AddCircle (2*π)) = n • (Ω : AddCircle (2*π)) at e
    rw [← AddCircle.coe_nsmul] at e
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp e)
    apply hv
    rw [← pg.sub_zsmul_eq k,hk,sub_sub_cancel]
    exact zero n
  exact fun _ hz => line_identity (g := fun _ => 0) hol (fun _ _ => differentiableAt_const _) re hz

end PlasmaLean.Circular.Construction.Flow.RotationSeries

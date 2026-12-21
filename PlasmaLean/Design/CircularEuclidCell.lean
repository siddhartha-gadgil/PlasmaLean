/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularRegularFraction
public import PlasmaLean.Design.CircularConfiningCore

/-! # Transporting Euclidean cell data to phase coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Liouville
open Set MeasureTheory Matrix Lorentz Fields

def cartField (B : Space → Space) (y : Vec3) : Vec3 := ⇑(B (WithLp.toLp 2 y))

theorem euclid_fraction {β a : ℝ} {B : Space → Space}
    {r : Space → ℝ} {U W : Set Space}
    (ha : a ≠ 0) (cr : Continuous r)
    (hk : IsCompact {y | 0 ≤ r y}) (hw : IsOpen W) (sub : {y | 0 ≤ r y} ⊆ W)
    (hb : ContDiffOn ℝ 1 B W)
    (hr : ∀ y, r y = 0 → ContDiffAt ℝ 2 r y)
    (reg : ∀ y, r y = 0 → fderiv ℝ r y ≠ 0)
    (nz : ∀ y, r y = 0 → B y ≠ 0)
    (tan : ∀ y, r y = 0 → fderiv ℝ r y (B y) = 0)
    (pb : 0 < β) (op : IsOpen U) (ne : U.Nonempty) (birth : ∀ x ∈ U, 0 ≤ r x)
    : ∃ K : ℝ, 0 < K ∧ ∀ L : ℝ, 0 < L →
    ∃ φ : ℝ → Phase → Phase, (∀ x, φ 0 x = x) ∧
    (∀ x t, 0 ≤ r (WithLp.toLp 2 (position (φ t x))) →
      HasDerivAt (fun u => φ u x) (lorentz (a*L) (cartField B) (φ t x)) t) ∧
    (∀ t, Function.Bijective (φ t)) ∧
    ∀ H : ℝ, 0 ≤ H → ∀ energy : Bool,
    0 < (ensemble (weight β energy)).real (position ⁻¹' ((WithLp.toLp 2) ⁻¹' U)) ∧
    (ensemble (weight β energy)).real
      (position ⁻¹' ((WithLp.toLp 2) ⁻¹' U) ∩ hits (fun x t => r (WithLp.toLp 2 (position (φ t x)))) H) /
      (ensemble (weight β energy)).real (position ⁻¹' ((WithLp.toLp 2) ⁻¹' U)) ≤ K*(1+H)/L := by
  let e : Vec3 ≃L[ℝ] Space := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have dr (y : Vec3) (h : r (e y) = 0) :
      fderiv ℝ (r ∘ e) y = (fderiv ℝ r (e y)).comp e.toContinuousLinearMap :=
    (((hr _ h).differentiableAt (by norm_num)).hasFDerivAt.comp y e.hasFDerivAt).fderiv
  refine regular_fraction (B := cartField B) (r := r ∘ e) (U := e ⁻¹' U) (W := e ⁻¹' W)
    ha (cr.comp e.continuous) (e.toHomeomorph.isCompact_preimage.mpr hk)
    (hw.preimage e.continuous) (fun _ h => sub h) ?_ ?_ ?_ ?_ ?_ pb
    (op.preimage e.continuous) (ne.preimage e.surjective) (fun _ h => birth _ h)
  · exact e.symm.contDiff.comp_contDiffOn (hb.comp e.contDiff.contDiffOn (mapsTo_preimage _ _))
  · exact fun y h => (hr _ h).comp y e.contDiff.contDiffAt
  · intro y h h0
    rw [dr y h] at h0
    apply reg _ h
    ext z
    obtain ⟨v,rfl⟩ := e.surjective z
    exact DFunLike.congr_fun h0 v
  · intro y h zero
    exact nz _ h (e.symm.map_eq_zero_iff.mp (dotProduct_self_eq_zero.mp zero))
  · intro y h
    rw [dr y h]
    change fderiv ℝ r (e y) (e (e.symm (B (e y)))) = 0
    rw [e.apply_symm_apply]
    exact tan _ h

end PlasmaLean.Circular.Liouville

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackEnergyMatch
public import PlasmaLean.Design.CircularWallClosedCore

/-! # Matched scalar Neumann data on an oriented surface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow



namespace SmoothBoundary

open Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical

open Construction.Flow.Persist

theorem tangent_of_normal_zero (i : CurvedFace) (q : AnglePoint) {W : Space}
    (h : inner ℝ W (i.N q) = 0) :
    ∃ v, fderiv ℝ i.toTestFace.map q v = W := by
  let A := (fderiv ℝ i.tube (0,q)).toLinearMap
  have inj : Function.Injective A := i.tube_imm i.normal_analytic q
  have sur : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank cartEquiv.toLinearEquiv.finrank_eq).mp inj
  obtain ⟨w,hw⟩ := sur W
  change fderiv ℝ i.tube (0,q) w = W at hw
  rw [i.tube_deriv i.normal_analytic] at hw
  rw [← hw,inner_add_left,i.normal,real_inner_smul_left,inner_neg_left,
    real_inner_self_eq_norm_sq,i.unit,one_pow] at h
  have e : w.1 = 0 := by linarith
  exact ⟨w.2,by simpa [e] using hw⟩

/-- Common potential trace and opposite outward fluxes for the interior
Dirichlet and exterior Neumann solutions. The face's N points inwards. -/
def Matched (i : CurvedFace) (q : AnglePoint → ℝ) :=
  ∃ (a : HarmonicSide (core i.R i.z)) (b : HarmonicSide (core i.R i.z)ᶜ),
    (∀ y, a.u (i.toTestFace.map y) = b.u (i.toTestFace.map y)) ∧
    (∀ y, inner ℝ (a.Y (i.toTestFace.map y)) (i.N y) =
      inner ℝ (b.Y (i.toTestFace.map y)) (i.N y)) ∧
    ∀ y, q y = i.area y * inner ℝ (b.Y (i.toTestFace.map y)) (i.N y)

theorem Matched.zero {i : CurvedFace} {q : AnglePoint → ℝ} (h : Matched i q)
    (out : i.Outward (core i.R i.z)) (op : IsOpen (core i.R i.z))
    (cp : IsCompact (closure (core i.R i.z))) : q = 0 := by
  obtain ⟨a,b,tr,matchN,val⟩ := h
  have eq := matched_zero i.emb op cp a b tr (fun y =>
    tangent_of_normal_zero i y (by rw [inner_sub_left]; exact sub_eq_zero.mpr (matchN y)))
  funext y
  have mem : i.toTestFace.map y ∈ closure (core i.R i.z) := by
    rw [i.closure_core_eq out]
    exact Or.inr (mem_range_self y)
  rw [val,← matchN,eq _ mem,inner_zero_left,mul_zero]
  rfl

end SmoothBoundary

end PlasmaLean.Circular.CoilControl

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditTransfer

/-! # Half-order normal lifts supported in an arbitrary physical collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

variable {Ψ : Space ≃ₜ Space} {D : Set Space}

open Metric

def normalWeight (Ψ : Space ≃ₜ Space) (i : CurvedFace) (q : Plane) : Space :=
  (i.fluxWeight q)⁻¹ • movedNormal Ψ i q

theorem normalWeight_smooth (r : RegularMove Ψ) (i : CurvedFace) :
    ContDiff ℝ 2 (normalWeight Ψ i) :=
  (i.fluxWeight_smooth.inv (fun q => (i.fluxWeight_pos q).ne')).smul
    ((r.normal_smooth i).of_le (by norm_num))

theorem normalWeight_periodic (Ψ : Space ≃ₜ Space) (i : CurvedFace) (j : Fin 3) :
    Periodic (fun q => normalWeight Ψ i q j) := by
  constructor
  · intro x y
    have h : i.toTestFace.map (x+2*π,y) = i.toTestFace.map (x,y) := by
      simpa using! i.emb.periodicTorus.torusMap_add_θ (x,y)
    simp only [normalWeight,i.fluxWeight_a,movedNormal_descends Ψ i _ _ h]
  intro x y
  have h : i.toTestFace.map (x,y+2*π) = i.toTestFace.map (x,y) := by
    simpa using! i.emb.periodicTorus.torusMap_add_φ (x,y)
  simp only [normalWeight,i.fluxWeight_u,movedNormal_descends Ψ i _ _ h]

theorem point_compact (Ψ : Space ≃ₜ Space) (i : CurvedFace) :
    IsCompact (range (movedPoint Ψ i)) := by
  change IsCompact (range (Ψ ∘ i.toTestFace.map))
  rw [range_comp]
  exact i.emb.periodicTorus.isCompact_range_torusMap.image Ψ.continuous

def polynomial (i : CurvedFace) (S : Finset FaceMode) (a : FaceMode → ℂ) : Label :=
  fun q => (i.fluxWeight q)⁻¹ * (facePoly S a q).re

theorem area_polynomial (i : CurvedFace) (S : Finset FaceMode) (a : FaceMode → ℂ) :
    areaSpeed i (polynomial i S a) = (fun q => (facePoly S a q).re) := by
  funext q
  change i.area q * ((i.fluxWeight q)⁻¹ * _) * i.speed q = _
  have e : i.speed q * i.area q * (i.fluxWeight q)⁻¹ = 1 :=
    mul_inv_cancel₀ (i.fluxWeight_pos q).ne'
  linear_combination (facePoly S a q).re * e

/-- An ambient vector realizing the polynomial normal data with the
physical half-order cost, in any preassigned open collar. -/
theorem moved_lift (r : RegularMove Ψ) (i : CurvedFace) (op : IsOpen D)
    (s : range (movedPoint Ψ i) ⊆ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ),
      ∃ Z : Space → Space, ContDiff ℝ 2 Z ∧ HasCompactSupport Z ∧ tsupport Z ⊆ D ∧
        component Ψ i Z = polynomial i S a ∧ motionEnergy Z ≤ C * modeMass S a := by
  let X := range (movedPoint Ψ i)
  have k : IsCompact X := point_compact Ψ i
  obtain ⟨δ,pδ,b⟩ := k.exists_cthickening_subset_open op s
  let K := Ψ ⁻¹' (thickening δ X)ᶜ
  let L := Ψ ⁻¹' cthickening δ X
  have ck : IsClosed K := isOpen_thickening.isClosed_compl.preimage Ψ.continuous
  have cl : IsCompact L := Ψ.isCompact_preimage.mpr k.cthickening
  have off : Disjoint K (range i.toTestFace.map) := by
    rw [disjoint_left]
    rintro _ h ⟨z,rfl⟩
    exact h (self_subset_thickening pδ X (mem_range_self z))
  obtain ⟨A,pA,w⟩ := vector_lift i ck off (normalWeight_smooth r i)
    (normalWeight_periodic Ψ i)
  obtain ⟨B,pB,t⟩ := transfer r cl
  refine ⟨B*A,mul_nonneg pB pA,?_⟩
  intro S a
  obtain ⟨V,c,h,z,e,m⟩ := w S a
  have sub : tsupport V ⊆ L := by
    apply closure_minimal _ cl.isClosed
    intro y hy
    apply thickening_subset_cthickening δ X
    by_contra no
    exact hy (z y no)
  refine ⟨V ∘ Ψ.symm,c.comp (r.backward.of_le (by norm_num)),h.comp_homeomorph _,?_,?_,?_⟩
  · apply (transfer_support Ψ V).trans
    rintro _ ⟨y,hy,rfl⟩
    exact b (sub hy)
  · funext q
    rw [component,movedPoint,Function.comp_apply,Ψ.symm_apply_apply,e,normalWeight,
      real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,r.normal_unit,
      one_pow,mul_one,polynomial,mul_comm]
  rw [mul_assoc]
  exact (t V (c.of_le (by norm_num)) sub).trans (mul_le_mul_of_nonneg_left m pB)

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallChanged

/-! # Integrability on thin normal layers and complementary changes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


open Metric

theorem CurvedFace.layer_bound (i : CurvedFace) {Ω : Set Space} (op : IsOpen Ω)
    (sub : range i.toTestFace.map ⊆ Ω) :
    ∃ d : ℝ, 0 < d ∧ ∀ (u v : Label), (∀ q, |u q| < d) → (∀ q, |v q| < d) →
      ∀ P : Space → ℝ, ContinuousOn P Ω → IntegrableOn P (i.tube '' layer u v) := by
  have ct := i.emb.periodicTorus.isCompact_range_torusMap
  obtain ⟨d,pd,inc⟩ := ct.exists_cthickening_subset_open op sub
  refine ⟨d,pd,?_⟩
  intro u v a b P cp
  apply ((cp.mono inc).integrableOn_compact ct.cthickening).mono_set
  rintro _ ⟨p,hp,rfl⟩
  apply mem_cthickening_of_dist_le _ (i.toTestFace.map p.2) _ _ (mem_range_self _)
  simp only [tube,ray,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_neg,i.unit,mul_one,
    Real.norm_eq_abs]
  exact (abs_lt.mpr ⟨(abs_lt.mp (a _)).1.trans hp.2.1,
    hp.2.2.trans_lt (abs_lt.mp (b _)).2⟩).le

theorem complement_gain_loss {D E W A B : Set Space} (d : D ⊆ W) (e : E ⊆ W)
    (gain : E \ D =ᵐ[volume] A) (loss : D \ E =ᵐ[volume] B) :
    ((W \ E) \ (W \ D) =ᵐ[volume] B) ∧ ((W \ D) \ (W \ E) =ᵐ[volume] A) := by
  rw [show (W \ E) \ (W \ D) = D \ E by grind,
    show (W \ D) \ (W \ E) = E \ D by grind]
  exact ⟨loss,gain⟩

end PlasmaLean.Circular.Construction.Flow.Persist

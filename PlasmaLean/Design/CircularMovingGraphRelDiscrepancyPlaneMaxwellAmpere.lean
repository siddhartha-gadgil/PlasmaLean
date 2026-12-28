/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellTransfer

/-! # The two three-dimensional evolution laws in an arbitrary frame -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Column Column.Change Column.Sheet Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open Cone (Tangent)
open scoped RealInnerProductSpace ContDiff ENNReal

variable (c : Coordinates) {T : ℝ} {D : Set Space} {φ : ℝ × Space → ℝ}
variable {X Y J : ℝ × ℝ → Space} {ρ : ℝ × ℝ → ℝ} {A : ℝ → Space}

theorem inner_rotate (v e : Space) : ⟪c.O.symm v,e⟫ = ⟪v,c.O e⟫ := by
  rw [← c.O.inner_map_map (c.O.symm v) e,c.O.apply_symm_apply]

theorem cross_rotate (e v : Space) : cross e (c.O.symm v) = c.O.symm (cross (c.O e) v) := by
  apply c.O.injective
  rw [c.proper,c.O.apply_symm_apply,c.O.apply_symm_apply]

def pair (X Y : ℝ × ℝ → Space) (e : Space) (z : ℝ × ℝ) :=
  (⟪X z,e⟫,cross e (Y z))

def forcing (J : ℝ × ℝ → Space) (e : Space) (z : ℝ × ℝ) := -⟪J z,e⟫

theorem vector_response (X Y J : ℝ × ℝ → Space) (e : Space) (φ : ℝ × Space → ℝ)
    (y : ℝ × Space) :
    response (lift c X) (lift c Y) (lift c J) e φ (WithLp.toLp 2 y) =
      full c φ (pair X Y (c.O e)) (forcing J (c.O e)) y := by
  change fderiv ℝ φ y (⟪c.O.symm (X (run c y)),e⟫,cross e (c.O.symm (Y (run c y)))) -
    φ y * ⟪c.O.symm (J (run c y)),e⟫ = _
  rw [full,pair,forcing,inner_rotate,inner_rotate,cross_rotate,mul_neg,sub_eq_add_neg]

theorem vector_face (A : ℝ → Space) (e : Space) (φ : ℝ × Space → ℝ) (t : ℝ) :
    face (trace c A) e φ t = ∫ x, φ (t,x) * ⟪A (c.axial x),c.O e⟫ := by
  simp only [face,trace,inner_rotate]

theorem signed (z : Evolves T X Y J A) (e : Space) :
    Tested T (pair X Y e) (forcing J e) (fun x => ⟪A x,e⟫) (fun x => ⟪X (T,x),e⟫) := by
  intro ψ a b h k _
  refine (z _ _ _ h k e).replace ?_ (fun _ => rfl)
  intro x
  simp only [bill,pair,forcing,differential,mul_neg,sub_eq_add_neg]

theorem dot_bounded {B : ℝ} (h : Line.Incident A B) (e : Space) :
    Line.Bounded (fun x => ⟪A x,e⟫) :=
  ⟨(show Continuous (fun x : Space => ⟪x,e⟫) from
    continuous_id.inner continuous_const).measurable.comp h.1,B * ‖e‖,fun x =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h.2 x) (norm_nonneg _))⟩

theorem evolution {B : ℝ} (p : 0 ≤ T) (k : IsCompact D)
    (u : Regular T X) (v : Regular T Y) (j : Regular T J)
    (i : Line.Incident A B) (law : Evolves T X Y J A) :
    Evolution T D (lift c X) (lift c Y) (lift c J) (trace c A)
      (trace c (fun x => X (T,x))) := by
  intro φ h e
  have q : Regular T (pair X Y (c.O e)) :=
    (u.prod v).comp (g := fun p => (⟪p.1,c.O e⟫,cross (c.O e) p.2))
      ((continuous_fst.inner continuous_const).prodMk
        (continuous_cross.comp (continuous_const.prodMk continuous_snd)))
  have w : Regular T (forcing J (c.O e)) :=
    j.comp (g := fun x => -⟪x,c.O e⟫) (continuous_id.inner continuous_const).neg
  obtain ⟨C,a⟩ := u.bound
  have g : Line.Incident (fun x => X (T,x)) C :=
    ⟨u.meas.comp (measurable_const.prodMk measurable_id),a _ ⟨p,le_rfl⟩⟩
  rw [section_formula k.measurableSet _ ?_,vector_face,vector_face]
  · simp_rw [vector_response]
    exact transfer c p k h q w (dot_bounded i _) (dot_bounded g _) (signed law _)
  intro t ht x hx
  rw [vector_response]
  exact off c h _ _ ht hx

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphFamily
public import PlasmaLean.Design.CircularMovingGraphInteriorFlux
public import PlasmaLean.Design.CircularMovingGraphDomains

/-! # Eulerian weak response from the actual graph metric -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

def Responds (U : Set Space) (B : Space → Space) (work : X → (Space → Space) → ℝ) :=
    ∃ u : X → gradientSpace U, ContDiffAt ℝ 1 u 0 ∧ u 0 = 0 ∧
      (∀ᶠ t in 𝓝 0, (∀ w, WeakCorrection D U B t w ↔ w = u t) ∧
        ∀ P : AmbientShift, (∀ s, P.move s '' U = U) →
          ContDiff ℝ 1 (fun s => P.pullGradient U s (u t))) ∧
      ∀ t, ∃ z : gradientSpace U,
        (z.val =ᵐ[volume.restrict U] fun x =>
          (fderiv ℝ u 0 t).val x - gradient (fun y => ⟪B y,D t y⟫) x) ∧
        ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
          (∫ x in U, ⟪z.val x,gradient φ x⟫) =
          work t (gradient φ)

theorem responds_of_flux (cp : IsCompact L)
    (sm : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2))
    (fix : ∀ t y, y ∉ L → D t y = 0) (mu : MeasurableSet U)
    (cb : ContDiff ℝ 2 B) (vac : ∀ x ∈ U ∩ L, fieldCurl B x = 0 ∧ fieldDiv B x = 0)
    {work : X → (Space → Space) → ℝ}
    (flux : ∀ t, ContDiff ℝ 2 (D t) → HasCompactSupport (D t) →
      ∀ φ : Space → ℝ, ContDiff ℝ 2 φ →
        (∫ x in U, ⟪fieldCurl (fun y => cross (D t y) (B y)) x,gradient φ x⟫) =
          work t (gradient φ)) : Responds D U B work := by
  obtain ⟨u,c,z,e,d⟩ := weak_family D cp sm fix mu cb vac
  refine ⟨u,c,z,e,?_⟩
  intro t
  obtain ⟨w,h,p⟩ := d t
  have cv : ContDiff ℝ 2 (D t) := sm.comp (contDiff_const.prodMk contDiff_id)
  have kv : HasCompactSupport (D t) := HasCompactSupport.of_support_subset_isCompact cp
    (fun x hx => Classical.byContradiction fun n => hx (fix _ _ n))
  exact ⟨w,h,fun φ cφ k => (p φ cφ k).trans (flux t cv kv φ cφ)⟩

/-- The three weak Neumann responses share the same graph deformation. -/
theorem stack_response (i o : CurvedFace) (cp : IsCompact L)
    (sm : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2))
    (fix : ∀ t y, y ∉ L → D t y = 0)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    {F G H : Space → Space} (cf : ContDiff ℝ 2 F) (cg : ContDiff ℝ 2 G) (ch : ContDiff ℝ 2 H)
    (vf : ∀ x ∈ core i.R i.z ∩ L, fieldCurl F x = 0 ∧ fieldDiv F x = 0)
    (vg : ∀ x ∈ (core o.R o.z \ core i.R i.z) ∩ L, fieldCurl G x = 0 ∧ fieldDiv G x = 0)
    (vh : ∀ x ∈ (core o.R o.z)ᶜ ∩ L, fieldCurl H x = 0 ∧ fieldDiv H x = 0)
    (fi : ∀ q, F (i.toTestFace.map q) = i.X (i.toTestFace.map q))
    (gi : ∀ q, G (i.toTestFace.map q) = i.Y (i.toTestFace.map q))
    (go : ∀ q, G (o.toTestFace.map q) = o.X (o.toTestFace.map q))
    (ho : ∀ q, H (o.toTestFace.map q) = o.Y (o.toTestFace.map q))
    {a b : X → Plane → ℝ}
    (vi : ∀ t q, ⟪D t (i.toTestFace.map q),i.N q⟫ = a t q)
    (vo : ∀ t q, ⟪D t (o.toTestFace.map q),o.N q⟫ = b t q) :
    Responds D (core i.R i.z) F (fun t => shapeWork i i.X (a t)) ∧
    Responds D (core o.R o.z \ core i.R i.z) G
      (fun t Y => shapeWork o o.X (b t) Y - shapeWork i i.Y (a t) Y) ∧
    Responds D (core o.R o.z)ᶜ H (fun t Y => -shapeWork o o.Y (b t) Y) := by
  have mi : MeasurableSet (core i.R i.z) :=
    (i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _).measurableSet
  have mo : MeasurableSet (core o.R o.z) :=
    (o.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _).measurableSet
  refine ⟨responds_of_flux D cp sm fix mi cf vf ?_,
    responds_of_flux D cp sm fix (mo.diff mi) cg vg ?_,
    responds_of_flux D cp sm fix mo.compl ch vh ?_⟩
  · exact fun t cv _ _ c => i.graph_interior_flux oi axis ci cv cf fi (vi t) c
  · exact fun t cv _ _ c => i.graph_shell_flux o oi oo axis ci co nest cv cg gi go (vi t) (vo t) c
  · exact fun t cv kv _ c => o.graph_exterior_work oo (nest (subset_closure axis)) co
      cv kv ch ho (vo t) c

/-- Both interfaces arise from one deformation, with support away from the
reference point and outside the protected region. -/
theorem graph_stack (i o : CurvedFace) {s : ℕ} (hs : 6 ≤ s) (pi : ∀ a b, 0 < i.R a b)
    (po : ∀ a b, 0 < o.R a b) {K U V : Set Space}
    (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K)
    {F G H : Space → Space} (cf : ContDiff ℝ 2 F) (cg : ContDiff ℝ 2 G) (ch : ContDiff ℝ 2 H)
    (vf : ∀ x ∈ core i.R i.z ∩ interior K, fieldCurl F x = 0 ∧ fieldDiv F x = 0)
    (vg : ∀ x ∈ (core o.R o.z \ core i.R i.z) ∩ interior K, fieldCurl G x = 0 ∧ fieldDiv G x = 0)
    (vh : ∀ x ∈ (core o.R o.z)ᶜ ∩ interior K, fieldCurl H x = 0 ∧ fieldDiv H x = 0)
    (fi : ∀ q, F (i.toTestFace.map q) = i.X (i.toTestFace.map q))
    (gi : ∀ q, G (i.toTestFace.map q) = i.Y (i.toTestFace.map q))
    (go : ∀ q, G (o.toTestFace.map q) = o.X (o.toTestFace.map q))
    (ho : ∀ q, H (o.toTestFace.map q) = o.Y (o.toTestFace.map q)) :
    ∃ (D : SurfacePair →ₗ[ℝ] (Space → Space)) (L : Set Space),
      IsCompact L ∧ L ⊆ interior K ∧ circle 0 ∉ L ∧
      ContDiff ℝ 2 (fun p : SurfacePair × Space => D p.1 p.2) ∧
      (∀ x y, y ∉ L → D x y = 0) ∧
      Responds D (core i.R i.z) F (fun t => shapeWork i i.X (synthesis s t.1)) ∧
      Responds D (core o.R o.z \ core i.R i.z) G
        (fun t Y => shapeWork o o.X (synthesis s t.2) Y - shapeWork i i.Y (synthesis s t.1) Y) ∧
      Responds D (core o.R o.z)ᶜ H (fun t Y => -shapeWork o o.Y (synthesis s t.2) Y) ∧
      ∀ᶠ x in 𝓝 (0 : SurfacePair), ∃ Φ : Space ≃ₜ Space, (∀ y, Φ y = y + D x y) ∧
        ContDiff ℝ 2 Φ ∧ ContDiff ℝ 2 Φ.symm ∧
        (∀ q, Φ (i.toTestFace.map q) = i.chart (synthesis s x.1) q) ∧
        (∀ q, Φ (o.toTestFace.map q) = o.chart (synthesis s x.2) q) ∧
        Φ '' core i.R i.z = core (i.movedR s x.1) (i.movedZ s x.1) ∧
        Φ '' core o.R o.z = core (o.movedR s x.2) (o.movedZ s x.2) ∧
        Stress.StackDomains (i.movedR s x.1) (i.movedZ s x.1)
          (o.movedR s x.2) (o.movedZ s x.2) (Φ '' U) (Φ '' V) K ∧
        closure (Φ '' core i.R i.z) ⊆ Φ '' core o.R o.z ∧
        closure (Φ '' core o.R o.z) ⊆ interior K := by
  obtain ⟨D,L,cp,sub,base,c,fix,fg,ev⟩ := i.graph_domains o hs pi po dom oi oo nest inside
  have axis : circle 0 ∈ core i.R i.z := by
    obtain ⟨δ,pδ,go'⟩ := oi
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(go' _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  have vi (t : SurfacePair) (q) : ⟪D t (i.toTestFace.map q),i.N q⟫ = synthesis s t.1 q := by
    have h : D t (i.toTestFace.map q) = synthesis s t.1 q • i.meridional q :=
      add_left_cancel (fg t q).1
    rw [h,real_inner_smul_left,i.meridional_normal,mul_one]
  have vo (t : SurfacePair) (q) : ⟪D t (o.toTestFace.map q),o.N q⟫ = synthesis s t.2 q := by
    have h : D t (o.toTestFace.map q) = synthesis s t.2 q • o.meridional q :=
      add_left_cancel (fg t q).2
    rw [h,real_inner_smul_left,o.meridional_normal,mul_one]
  obtain ⟨a,b,d⟩ := stack_response D i o cp c fix oi oo axis dom.ci dom.co nest cf cg ch
    (fun x h => vf x ⟨h.1,sub h.2⟩) (fun x h => vg x ⟨h.1,sub h.2⟩)
    (fun x h => vh x ⟨h.1,sub h.2⟩) fi gi go ho vi vo
  exact ⟨D,L,cp,sub,base,c,fix,a,b,d,ev⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

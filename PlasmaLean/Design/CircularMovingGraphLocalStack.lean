/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphStack
public import PlasmaLean.Design.CircularMovingDoubleExtension

/-! # Weak response for fields defined near the displaced regions -/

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

/-- Only the part of a closed region touched by the displacement needs an
open neighborhood on which the prescribed field has two derivatives. -/
def LocalRegular (C L : Set Space) (B : Space → Space) :=
  ∃ Ω : Set Space, IsOpen Ω ∧ C ∩ L ⊆ Ω ∧ ContDiffOn ℝ 2 B Ω

theorem LocalRegular.mono {C L' : Set Space} (h : LocalRegular C L B) (sub : L' ⊆ L) :
    LocalRegular C L' B := by
  obtain ⟨Ω,op,inc,c⟩ := h
  exact ⟨Ω,op,fun _ m => inc ⟨m.1,sub m.2⟩,c⟩

theorem LocalRegular.extend {C : Set Space} (h : LocalRegular C L B)
    (cl : IsClosed C) (cp : IsCompact L) :
    ∃ Y : Space → Space, ContDiff ℝ 2 Y ∧ HasCompactSupport Y ∧
      ∀ x ∈ C ∩ L, Y =ᶠ[𝓝 x] B := by
  obtain ⟨Ω,op,inc,c⟩ := h
  exact CurvedFace.cut_regular (cp.of_isClosed_subset (cl.inter cp.isClosed) inter_subset_right)
    op inc le_rfl c

/-- The weak equation and its Eulerian correction depend only on the field
germs in the support of the displacement. -/
theorem Responds.congr (cp : IsCompact L) (fix : ∀ t y, y ∉ L → D t y = 0)
    (mu : MeasurableSet U) {work : X → (Space → Space) → ℝ}
    (r : Responds D U V work) (eq : ∀ x ∈ U ∩ L, V =ᶠ[𝓝 x] B) :
    Responds D U B work := by
  obtain ⟨u,c,z,e,d⟩ := r
  refine ⟨u,c,z,?_,?_⟩
  · filter_upwards [e] with t ht
    refine ⟨fun w => ?_,ht.2⟩
    rw [← ht.1 w]
    have a (v : gradientSpace U) : (∫ y in U, ⟪B y - metric D t y (B y),v.val y⟫) =
        ∫ y in U, ⟪V y - metric D t y (V y),v.val y⟫ := by
      apply setIntegral_congr_fun mu
      intro x hx
      by_cases m : x ∈ L
      · simp only [(eq x ⟨hx,m⟩).self_of_nhds]
      simp [metric_off D cp fix t x m]
    simp only [WeakCorrection,a]
  · intro t
    obtain ⟨w,p,h⟩ := d t
    refine ⟨w,p.trans ?_,h⟩
    filter_upwards [ae_restrict_mem mu] with x hx
    have he : (fun y => ⟪V y,D t y⟫) =ᶠ[𝓝 x] fun y => ⟪B y,D t y⟫ := by
      by_cases m : x ∈ L
      · filter_upwards [eq x ⟨hx,m⟩] with y hy
        simp [hy]
      filter_upwards [cp.isClosed.isOpen_compl.mem_nhds m] with y hy
      simp [fix t y hy]
    simp only [he.gradient_eq]

private theorem transfer {C : Set Space} (sub : U ⊆ C)
    (eq : ∀ x ∈ C ∩ L, V =ᶠ[𝓝 x] B)
    (vac : ∀ x ∈ U ∩ L, fieldCurl B x = 0 ∧ fieldDiv B x = 0) :
    ∀ x ∈ U ∩ L, fieldCurl V x = 0 ∧ fieldDiv V x = 0 := by
  intro x hx
  rw [fieldCurl,fieldDiv,(eq x ⟨sub hx.1,hx.2⟩).fderiv_eq]
  exact vac x hx

/-- The three weak Neumann responses share the same graph deformation. -/
theorem stack_response_local (i o : CurvedFace) (cp : IsCompact L)
    (sm : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2))
    (fix : ∀ t y, y ∉ L → D t y = 0)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    {F G H : Space → Space}
    (li : range i.toTestFace.map ⊆ L) (lo : range o.toTestFace.map ⊆ L)
    (cf : LocalRegular (closure (core i.R i.z)) L F)
    (cg : LocalRegular (closure (core o.R o.z) \ core i.R i.z) L G)
    (ch : LocalRegular (core o.R o.z)ᶜ L H)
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
  have op (j : CurvedFace) : IsOpen (core j.R j.z) :=
    j.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have ri : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
    rw [i.closure_core_eq oi]
    exact subset_union_right
  have ro : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq oo]
    exact subset_union_right
  obtain ⟨F',cF,_,ef⟩ := cf.extend isClosed_closure cp
  obtain ⟨G',cG,_,eg⟩ := cg.extend (isClosed_closure.sdiff (op i)) cp
  obtain ⟨H',cH,_,eh⟩ := ch.extend (op o).isClosed_compl cp
  have shell : core o.R o.z \ core i.R i.z ⊆ closure (core o.R o.z) \ core i.R i.z :=
    fun _ m => ⟨subset_closure m.1,m.2⟩
  have p (q) : i.toTestFace.map q ∉ core i.R i.z :=
    fun h => disjoint_left.mp i.core_off h (mem_range_self q)
  have r (q) : o.toTestFace.map q ∉ core o.R o.z :=
    fun h => disjoint_left.mp o.core_off h (mem_range_self q)
  obtain ⟨u,v,w⟩ := stack_response D i o cp sm fix oi oo axis ci co nest cF cG cH
    (transfer subset_closure ef vf) (transfer shell eg vg) (transfer (Subset.refl _) eh vh)
    (fun q => (ef _ ⟨ri (mem_range_self q),li (mem_range_self q)⟩).self_of_nhds.trans (fi q))
    (fun q => (eg _ ⟨⟨subset_closure (nest (ri (mem_range_self q))),p q⟩,
      li (mem_range_self q)⟩).self_of_nhds.trans (gi q))
    (fun q => (eg _ ⟨⟨ro (mem_range_self q),fun m => r q (nest (subset_closure m))⟩,
      lo (mem_range_self q)⟩).self_of_nhds.trans (go q))
    (fun q => (eh _ ⟨r q,lo (mem_range_self q)⟩).self_of_nhds.trans (ho q)) vi vo
  exact ⟨Responds.congr D cp fix mi u (fun x m => ef x ⟨subset_closure m.1,m.2⟩),
    Responds.congr D cp fix (mo.diff mi) v (fun x m => eg x ⟨shell m.1,m.2⟩),
    Responds.congr D cp fix mo.compl w eh⟩

/-- Both interfaces arise from one deformation, with support away from the
reference point and outside the protected region. -/
theorem graph_stack_local (i o : CurvedFace) {s : ℕ} (hs : 6 ≤ s) (pi : ∀ a b, 0 < i.R a b)
    (po : ∀ a b, 0 < o.R a b) {K U V : Set Space}
    (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K)
    {F G H : Space → Space}
    (cf : LocalRegular (closure (core i.R i.z)) (interior K) F)
    (cg : LocalRegular (closure (core o.R o.z) \ core i.R i.z) (interior K) G)
    (ch : LocalRegular (core o.R o.z)ᶜ (interior K) H)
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
  let M := L ∪ (range i.toTestFace.map ∪ range o.toTestFace.map)
  have cm : IsCompact M := cp.union (i.emb.periodicTorus.isCompact_range_torusMap.union
    o.emb.periodicTorus.isCompact_range_torusMap)
  have sub' : M ⊆ interior K := by
    apply union_subset sub
    apply union_subset
    · apply Subset.trans _ (nest.trans (subset_closure.trans inside))
      rw [i.closure_core_eq oi]
      exact subset_union_right
    apply Subset.trans _ inside
    rw [o.closure_core_eq oo]
    exact subset_union_right
  have fm (t y) (h : y ∉ M) : D t y = 0 := fix t y (fun m => h (Or.inl m))
  obtain ⟨a,b,d⟩ := stack_response_local D i o cm c fm oi oo axis dom.ci dom.co nest
    (fun _ m => Or.inr (Or.inl m)) (fun _ m => Or.inr (Or.inr m))
    (cf.mono sub') (cg.mono sub') (ch.mono sub')
    (fun x h => vf x ⟨h.1,sub' h.2⟩) (fun x h => vg x ⟨h.1,sub' h.2⟩)
    (fun x h => vh x ⟨h.1,sub' h.2⟩) fi gi go ho vi vo
  exact ⟨D,L,cp,sub,base,c,fix,a,b,d,ev⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

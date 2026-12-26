/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphNormalStack
public import PlasmaLean.Design.CircularMovingGraphCascadeSides
public import PlasmaLean.Design.CircularMovingTangentialApprox

/-! # Tangential boundary currents for nonlinear vacuum corrections -/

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
open AmbientShift
open scoped ContDiff

def CurrentTraces (i o : CurvedFace) (m : ℕ)
    (a : gradientSpace (core i.R i.z)) (b : gradientSpace (core o.R o.z \ core i.R i.z))
    (c : gradientSpace (core o.R o.z)ᶜ)
    : Prop :=
    ∃ (J₁ J₂ : BoundaryCurrent m i) (J₃ J₄ : BoundaryCurrent m o),
      ∀ A : Space → Space, ContDiff ℝ 2 A → HasCompactSupport A →
        (∫ x in core i.R i.z, ⟪fieldCurl A x,a.val x⟫) = -J₁.pair A ∧
        (∫ x in core o.R o.z \ core i.R i.z, ⟪fieldCurl A x,b.val x⟫) =
          J₂.pair A - J₃.pair A ∧
        (∫ x in (core o.R o.z)ᶜ, ⟪fieldCurl A x,c.val x⟫) = J₄.pair A

def RegularOnSupport (C L : Set Space) (B : Space → Space) :=
  ∃ Ω : Set Space, IsOpen Ω ∧ C ∩ L ⊆ Ω ∧ ContDiffOn ℝ 14 B Ω

theorem RegularOnSupport.localRegular {C L : Set Space} {B : Space → Space}
    (h : RegularOnSupport C L B) : LocalRegular C L B := by
  obtain ⟨Ω,op,sub,c⟩ := h
  exact ⟨Ω,op,sub,c.of_le (by norm_num)⟩

/-- The nonlinear corrections have four classical tangential currents
in reference coordinates. -/
theorem graph_stack_currents (i o : CurvedFace) {s : ℕ} (hs : 19 ≤ s) (pi : ∀ a b, 0 < i.R a b)
    (po : ∀ a b, 0 < o.R a b) {K U V : Set Space}
    (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K)
    {F G H : Space → Space}
    (cf : RegularOnSupport (closure (core i.R i.z)) (interior K) F)
    (cg : RegularOnSupport (closure (core o.R o.z) \ core i.R i.z) (interior K) G)
    (ch : RegularOnSupport (core o.R o.z)ᶜ (interior K) H)
    (vf : ∀ x ∈ core i.R i.z ∩ interior K, fieldCurl F x = 0 ∧ fieldDiv F x = 0)
    (vg : ∀ x ∈ (core o.R o.z \ core i.R i.z) ∩ interior K, fieldCurl G x = 0 ∧ fieldDiv G x = 0)
    (vh : ∀ x ∈ (core o.R o.z)ᶜ ∩ interior K, fieldCurl H x = 0 ∧ fieldDiv H x = 0)
    (fi : ∀ q, F (i.toTestFace.map q) = i.X (i.toTestFace.map q))
    (gi : ∀ q, G (i.toTestFace.map q) = i.Y (i.toTestFace.map q))
    (go : ∀ q, G (o.toTestFace.map q) = o.X (o.toTestFace.map q))
    (ho : ∀ q, H (o.toTestFace.map q) = o.Y (o.toTestFace.map q)) :
    ∃ (D : SurfacePair →ₗ[ℝ] (Space → Space)) (L : Set Space),
      IsCompact L ∧ L ⊆ interior K ∧ circle 0 ∉ L ∧
      ContDiff ℝ 15 (fun p : SurfacePair × Space => D p.1 p.2) ∧
      (∀ x y, y ∉ L → D x y = 0) ∧
      ShiftEnergy i o s D L ∧
      Responds D (core i.R i.z) F (fun t => shapeWork i i.X (synthesis s t.1)) ∧
      Responds D (core o.R o.z \ core i.R i.z) G
        (fun t Y => shapeWork o o.X (synthesis s t.2) Y - shapeWork i i.Y (synthesis s t.1) Y) ∧
      Responds D (core o.R o.z)ᶜ H (fun t Y => -shapeWork o o.Y (synthesis s t.2) Y) ∧
      CollarH1 D (core i.R i.z) F i ∧
      CollarH1 D (core o.R o.z \ core i.R i.z) G i ∧
      CollarH1 D (core o.R o.z \ core i.R i.z) G o ∧
      CollarH1 D (core o.R o.z)ᶜ H o ∧
      CollarH2 D (core i.R i.z) F i 4 ∧
      CollarH2 D (core o.R o.z \ core i.R i.z) G i 4 ∧
      CollarH2 D (core o.R o.z \ core i.R i.z) G o 4 ∧
      CollarH2 D (core o.R o.z)ᶜ H o 4 ∧
      ∀ᶠ x in 𝓝 (0 : SurfacePair), (∀ a b c,
        WeakCorrection D (core i.R i.z) F x a →
        WeakCorrection D (core o.R o.z \ core i.R i.z) G x b →
        WeakCorrection D (core o.R o.z)ᶜ H x c → CurrentTraces i o 9 a b c) ∧
        ∃ Φ : Space ≃ₜ Space, (∀ y, Φ y = y + D x y) ∧
        ContDiff ℝ 2 Φ ∧ ContDiff ℝ 2 Φ.symm ∧
        (∀ q, Φ (i.toTestFace.map q) = i.chart (synthesis s x.1) q) ∧
        (∀ q, Φ (o.toTestFace.map q) = o.chart (synthesis s x.2) q) ∧
        Φ '' core i.R i.z = core (i.movedR s x.1) (i.movedZ s x.1) ∧
        Φ '' core o.R o.z = core (o.movedR s x.2) (o.movedZ s x.2) ∧
        Stress.StackDomains (i.movedR s x.1) (i.movedZ s x.1)
          (o.movedR s x.2) (o.movedZ s x.2) (Φ '' U) (Φ '' V) K ∧
        closure (Φ '' core i.R i.z) ⊆ Φ '' core o.R o.z ∧
        closure (Φ '' core o.R o.z) ⊆ interior K := by
  obtain ⟨D,L,cp,sub,base,c,fix,shift,a,b,d,bi,bg,bg',bo,ev⟩ :=
    graph_stack_local_order i o (n := 15) (by norm_num) hs pi po dom oi oo nest inside
      cf.localRegular cg.localRegular ch.localRegular vf vg vh fi gi go ho
  have sm : ContDiff ℝ 2 (fun p : SurfacePair × Space => D p.1 p.2) := c.of_le (by norm_num)
  have sp (x) : ContDiff ℝ 15 (D x) := c.comp (contDiff_const.prodMk contDiff_id)
  have axis : circle 0 ∈ core i.R i.z := by
    obtain ⟨δ,pδ,go'⟩ := oi
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(go' _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  obtain ⟨Ωi,opi,si,ci⟩ := cf
  obtain ⟨Ωg,opg,sg,cg'⟩ := cg
  obtain ⟨Ωo,opo,so,co⟩ := ch
  have sg' : closure (core o.R o.z \ core i.R i.z) ∩ L ⊆ Ωg := by
    have inc : closure (core o.R o.z \ core i.R i.z) ⊆ closure (core o.R o.z) \ core i.R i.z :=
      closure_minimal (fun _ h => ⟨subset_closure h.1,h.2⟩) (isClosed_closure.sdiff dom.oi)
    exact fun _ h => sg ⟨inc h.1,sub h.2⟩
  have si' : closure (core i.R i.z) ∩ L ⊆ Ωi := fun _ h => si ⟨h.1,sub h.2⟩
  have so' : closure (core o.R o.z)ᶜ ∩ L ⊆ Ωo := by
    rw [dom.oo.isClosed_compl.closure_eq]
    exact fun _ h => so ⟨h.1,sub h.2⟩
  have c8 (x) : ContDiff ℝ (↑(4+4 : ℕ)) (D x) := (sp x).of_le (by norm_num)
  have sep : Disjoint (range i.toTestFace.map) (range o.toTestFace.map) := by
    have incl : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
      rw [i.closure_core_eq oi]
      exact subset_union_right
    exact disjoint_left.mpr fun _ h => pathComponentIn_subset (nest (incl h))
  obtain ⟨t₂,t₃⟩ := shell_collars_two (n := 4) D cp sm fix c8 opg
    (cg'.of_le (by norm_num)) i o sep sg'
  refine ⟨D,L,cp,sub,base,c,fix,shift,a,b,d,bi,bg,bg',bo,
    core_collar_two D cp sm fix c8 opi (ci.of_le (by norm_num)) i si',t₂,t₃,
    exterior_collar_two D cp sm fix c8 opo (co.of_le (by norm_num)) o
      (fun _ m => so ⟨m.1,sub m.2⟩),?_⟩
  filter_upwards [ev,correction_regular (n := 14) D cp sm fix dom.oi.measurableSet opi si' ci,
    correction_regular (n := 14) D cp sm fix (dom.oo.measurableSet.diff dom.oi.measurableSet) opg sg' cg',
    correction_regular (n := 14) D cp sm fix dom.oo.measurableSet.compl opo so' co] with x ex ri rg ro
  refine ⟨?_,ex⟩
  intro u v w hu hv hw
  exact angular_currents_two u v w (ri (sp x) u hu) (rg (sp x) v hv) (ro (sp x) w hw)
    (s := 13) (by norm_num) (by norm_num) oi oo axis dom.ci dom.co nest

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

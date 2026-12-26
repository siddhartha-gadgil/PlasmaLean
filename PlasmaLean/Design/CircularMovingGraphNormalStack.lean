/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSmoothLiftDomains
public import PlasmaLean.Design.CircularMovingGraphLocalStack
public import PlasmaLean.Design.CircularMovingGraphNormalDomains
public import PlasmaLean.Design.CircularMovingGraphNormalCartesian

/-! # Weak response with Cartesian energy derivatives on all four sides -/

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
open scoped RealInnerProductSpace ContDiff

/-- The same displacement has the endpoint energy bound for both angular actions. -/
def ShiftEnergy (i o : CurvedFace) (s : ℕ) (D : SurfacePair →ₗ[ℝ] (Space → Space))
    (L : Set Space) : Prop :=
  (∀ x y, y ∉ range i.toTestFace.map ∪ range o.toTestFace.map → ContDiffAt ℝ ∞ (D x) y) ∧
  ∀ e f : Plane, (∀ k, |angularRate k e| ≤ R k 0) → (∀ k, |angularRate k f| ≤ R k 0) →
    ∃ P : AmbientShift, P.Translates i e ∧ P.Translates o f ∧
      (∀ t y, y ∉ L → P.move t y = y) ∧
      ∀ x, Summable (fun j : ℕ => ((2:ℝ)^j)^(2*(s-1)+1) *
        motionEnergy (shiftedMotion P (D x) s j))

/-- The same higher-order graph simultaneously realizes the three weak responses
and the four one-sided Cartesian Sobolev estimates. -/
theorem graph_stack_local_order (i o : CurvedFace) {s : ℕ} {n : ℕ} (hn : 3 ≤ n) (hs : n + 4 ≤ s) (pi : ∀ a b, 0 < i.R a b)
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
      ContDiff ℝ n (fun p : SurfacePair × Space => D p.1 p.2) ∧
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
  obtain ⟨D,L,cp,sub,base,c,fix,fg,away,shift,ev⟩ := i.damped_domains o
    (le_trans (show 2 ≤ 3 by norm_num) hn) hs pi po dom oi oo nest inside
  have sm : ContDiff ℝ 2 (fun p : SurfacePair × Space => D p.1 p.2) :=
    c.of_le (by exact_mod_cast (show 2 ≤ n by omega))
  have sp (t) : ContDiff ℝ 3 (D t) :=
    (c.of_le (by exact_mod_cast hn : (3 : WithTop ℕ∞) ≤ n)).comp (contDiff_const.prodMk contDiff_id)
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
  obtain ⟨a,b,d⟩ := stack_response_local D i o cm sm fm oi oo axis dom.ci dom.co nest
    (fun _ m => Or.inr (Or.inl m)) (fun _ m => Or.inr (Or.inr m))
    (cf.mono sub') (cg.mono sub') (ch.mono sub')
    (fun x h => vf x ⟨h.1,sub' h.2⟩) (fun x h => vg x ⟨h.1,sub' h.2⟩)
    (fun x h => vh x ⟨h.1,sub' h.2⟩) fi gi go ho vi vo
  obtain ⟨Ωi,opi,si,ci⟩ := cf.mono sub
  obtain ⟨Ωg,opg,sg,cg'⟩ := cg.mono sub
  obtain ⟨Ωo,opo,so,co⟩ := ch.mono sub
  have sep : Disjoint (range i.toTestFace.map) (range o.toTestFace.map) := by
    have incl : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
      rw [i.closure_core_eq oi]
      exact subset_union_right
    exact disjoint_left.mpr fun _ h => pathComponentIn_subset (nest (incl h))
  have sg' : closure (core o.R o.z \ core i.R i.z) ∩ L ⊆ Ωg := by
    have inc : closure (core o.R o.z \ core i.R i.z) ⊆ closure (core o.R o.z) \ core i.R i.z :=
      closure_minimal (fun _ h => ⟨subset_closure h.1,h.2⟩) (isClosed_closure.sdiff dom.oi)
    exact fun _ h => sg ⟨inc h.1,h.2⟩
  obtain ⟨bi,bo⟩ := shell_collars D cp sm fix sp opg (cg'.of_le (by norm_num)) i o sep sg'
  exact ⟨D,L,cp,sub,base,c,fix,⟨away,shift⟩,a,b,d,
    core_collar D cp sm fix sp opi (ci.of_le (by norm_num)) i si,bi,bo,
    exterior_collar D cp sm fix sp opo (co.of_le (by norm_num)) o so,ev⟩

/-- At order seven, the joint graph deformation is C³ and each correction is
locally H¹ on a fixed neighborhood of every incident boundary. -/
theorem graph_stack_local_h1 (i o : CurvedFace) {s : ℕ} (hs : 7 ≤ s) (pi : ∀ a b, 0 < i.R a b)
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
      ContDiff ℝ 3 (fun p : SurfacePair × Space => D p.1 p.2) ∧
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
  simpa using graph_stack_local_order i o (n := 3) (by norm_num) hs pi po dom oi oo nest inside
    cf cg ch vf vg vh fi gi go ho

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

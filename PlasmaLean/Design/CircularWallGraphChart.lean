/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallReady
public import PlasmaLean.Design.CircularWallStretch

/-! # Variable-height normal charts for a curved face -/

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

structure Height (b : Label) (d : ℝ) : Prop where
  reg : ContDiff ℝ 1 b
  px : ∀ x y, b (x+2*π,y) = b (x,y)
  py : ∀ x y, b (x,y+2*π) = b (x,y)
  small : ∀ q, b q ∈ Ioo 0 d

theorem Height.injective {b : Label} {d : ℝ} (h : Height b d) :
    Function.Injective (stretch b) := by
  rintro ⟨x,q⟩ ⟨y,v⟩ e
  obtain ⟨a,rfl⟩ := Prod.mk.inj e
  exact Prod.ext (mul_right_cancel₀ (h.small q).1.ne' a) rfl

theorem CurvedFace.graph_chart (i : CurvedFace) {Ω : Set Space}
    (op : IsOpen Ω) (sub : range i.toTestFace.map ⊆ Ω) :
    ∃ d : ℝ, 0 < d ∧ ∀ b : Label, Height b d →
      InjOn (i.tube ∘ stretch b) (openCell 1) ∧
      (∀ p ∈ cutBox 1, 0 < boxJac cartEquiv (i.tube ∘ stretch b) p) ∧
      MapsTo (i.tube ∘ stretch b) (cutBox 1) Ω ∧
      Joins 1 Ω (fun p => i.toTestFace.map p.2) (i.tube ∘ stretch b) ∧
      ∀ Q : BoxPoint → Space, Angles Q →
        (∀ x ∈ cutBox 1, ContDiffAt ℝ 1 Q x) →
        (∀ x ∈ cutBox 1, dist (Q x) ((i.tube ∘ stretch b) x) ≤ d) →
        Joins 1 Ω (fun p => i.toTestFace.map p.2) Q := by
  obtain ⟨a,pa,ready⟩ := i.ready_chart op sub
  obtain ⟨r,pr,inc⟩ := i.emb.periodicTorus.isCompact_range_torusMap.exists_thickening_subset_open
    op sub
  let d := min (a/2) (r/2)
  have pd : 0 < d := lt_min (half_pos pa) (half_pos pr)
  obtain ⟨inj,jac,mt,_,_⟩ := ready d pd ((min_le_left _ _).trans_lt (half_lt_self pa))
  refine ⟨d,pd,?_⟩
  intro b hb
  have mc : MapsTo (stretch b) (cutBox 1) (cutBox d) := by
    intro p hp
    obtain ⟨bp,bd⟩ := hb.small p.2
    exact ⟨⟨mul_nonneg hp.1.1 bp.le,(mul_le_of_le_one_left bp.le hp.1.2).trans bd.le⟩,hp.2⟩
  have mo : MapsTo (stretch b) (openCell 1) (openCell d) := by
    intro p hp
    obtain ⟨bp,bd⟩ := hb.small p.2
    exact ⟨⟨mul_pos hp.1.1 bp,(mul_le_of_le_one_left bp.le hp.1.2.le).trans_lt bd⟩,hp.2⟩
  have near (Q : BoxPoint → Space) (ang : Angles Q)
      (cq : ∀ x ∈ cutBox 1, ContDiffAt ℝ 1 Q x)
      (bd : ∀ x ∈ cutBox 1, dist (Q x) ((i.tube ∘ stretch b) x) ≤ d) :
      Joins 1 Ω (fun p => i.toTestFace.map p.2) Q := by
    refine ⟨fun x _ => ((i.ak x.2 trivial).comp analyticAt_snd).contDiffAt,cq,
      i.base_angles,ang,?_⟩
    intro t ht x hx
    refine inc (mem_thickening_iff.mpr ⟨i.toTestFace.map x.2,mem_range_self _,?_⟩)
    have a : dist (i.tube (stretch b x)) (i.toTestFace.map x.2) = x.1*b x.2 := by
      simp [tube,ray,stretch,dist_eq_norm,norm_smul,i.unit,
        abs_of_nonneg hx.1.1,abs_of_pos (hb.small x.2).1]
    have c : dist (Q x) (i.toTestFace.map x.2) < r := by
      have l := dist_triangle (Q x) (i.tube (stretch b x)) (i.toTestFace.map x.2)
      rw [a] at l
      have f : dist (Q x) (i.tube (stretch b x)) ≤ d := bd x hx
      have u := (mul_le_of_le_one_left (hb.small x.2).1.le hx.1.2).trans_lt (hb.small x.2).2
      linarith [show d ≤ r/2 from min_le_right _ _]
    simp only [collapse,Pi.sub_apply,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) (by rwa [← dist_eq_norm])
  refine ⟨inj.comp hb.injective.injOn mo,?_,mt.comp mc,near _ ?_ ?_ (fun x _ => by
    simpa using pd.le),near⟩
  · intro p hp
    rw [stretch_jac hb.reg]
    exact mul_pos (jac _ (mc hp)) (abs_pos.mpr (hb.small p.2).1.ne')
  · constructor <;> intros <;> simp only [Function.comp_apply,stretch,hb.px,hb.py,
      i.tube_angles.1,i.tube_angles.2]
  · intro p _
    exact (i.tube_analytic i.normal_analytic _ trivial).contDiffAt.comp p
      (stretch_regular hb.reg).contDiffAt

end PlasmaLean.Circular.Construction.Flow.Persist

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStressBalance

/-! # Weak divergence law across two nested interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Stress
open Fields Vacuum

open PolynomialField Design.RationalStellarator Forms Contract Rotation Harmonic Axis Control
open Set Filter Topology MeasureTheory PhaseData Fields.QSRank
open scoped Classical

/-- The middle field only needs a neighbourhood of the closed shell and its interfaces. -/
structure StackDomains (R z S w : ℝ → ℝ → ℝ) (U V W : Set Space) : Prop where
  inner : EmbeddedTorus R z
  outer : EmbeddedTorus S w
  oi : IsOpen (core R z)
  oo : IsOpen (core S w)
  ci : IsCompact (closure (core R z))
  co : IsCompact (closure (core S w))
  nested : core R z ⊆ core S w
  first : closure (core R z) ⊆ U
  middle : closure (core S w) \ core R z ⊆ V
  inside : range (torusMap R z) ⊆ U ∩ V
  outside : range (torusMap S w) ⊆ V ∩ W

variable {R z S w : ℝ → ℝ → ℝ} {U V W : Set Space} {F G H : Space → Space}

theorem weak_stack (d : StackDomains R z S w U V W)
    (ou : IsOpen U) (ov : IsOpen V) (ow : IsOpen W)
    (df : ContDiffOn ℝ 1 F U) (dg : ContDiffOn ℝ 1 G V) (dh : ContDiffOn ℝ 1 H W)
    (zf : ∀ x ∈ U, fieldDiv F x = 0) (zg : ∀ x ∈ V, fieldDiv G x = 0)
    (zh : ∀ x ∈ W, fieldDiv H x = 0)
    (ji : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = F (torusMap R z y) - G (torusMap R z y))
    (jo : ∀ y, ∃ v, fderiv ℝ (torusMap S w) y v = G (torusMap S w y) - H (torusMap S w y)) :
    WeakSolenoidal (core S w ∪ W) ((core R z).piecewise F ((core S w).piecewise G H)) := by
  intro ψ test cp sub
  have i := d.inner.periodicTorus.isCompact_range_torusMap.isClosed
  have o := d.outer.periodicTorus.isCompact_range_torusMap.isClosed
  obtain ⟨A,ca,ka,ea⟩ := localize ou (isClosed_closure.union i) df zf test cp
    (fun _ h => h.2.elim (fun m => d.first m) (fun m => (d.inside m).1))
  obtain ⟨B,cb,kb,eb⟩ := localize ov (((isClosed_closure.inter d.oi.isClosed_compl).union i).union o)
    dg zg test cp (fun _ h => h.2.elim (fun e => e.elim (fun m => d.middle m)
      (fun m => (d.inside m).2)) (fun m => (d.outside m).1))
  obtain ⟨C,cc,kc,ec⟩ := localize ow (d.oo.isClosed_compl.union o) dh zh test cp
    (fun _ h => h.2.elim (fun m => (sub h.1).resolve_left m) (fun m => (d.outside m).2))
  have ti (y) : ∃ v, fderiv ℝ (torusMap R z) y v = (A-B) (torusMap R z y) := by
    obtain ⟨v,hv⟩ := ji y
    refine ⟨ψ (torusMap R z y) • v,?_⟩
    rw [map_smul,hv,Pi.sub_apply,(ea _ (Or.inr (mem_range_self y))).1,
      (eb _ (Or.inl (Or.inr (mem_range_self y)))).1,smul_sub]
  have to' (y) : ∃ v, fderiv ℝ (torusMap S w) y v = (B-C) (torusMap S w y) := by
    obtain ⟨v,hv⟩ := jo y
    refine ⟨ψ (torusMap S w y) • v,?_⟩
    rw [map_smul,hv,Pi.sub_apply,(eb _ (Or.inr (mem_range_self y))).1,
      (ec _ (Or.inr (mem_range_self y))).1,smul_sub]
  have eq : (fun x => fderiv ℝ ψ x ((core R z).piecewise F ((core S w).piecewise G H) x)) =
      fieldDiv C + (core S w).indicator (fieldDiv (B-C)) +
      (core R z).indicator (fieldDiv (A-B)) := by
    funext x
    have diff {X Y : Space → Space} (a : ContDiff ℝ 1 X) (b : ContDiff ℝ 1 Y) :
        fieldDiv (X-Y) x = fieldDiv X x - fieldDiv Y x := by
      rw [fieldDiv,fieldDiv,fieldDiv,fderiv_sub (a.differentiable one_ne_zero x)
        (b.differentiable one_ne_zero x),divOp_sub]
    rw [Pi.add_apply,Pi.add_apply]
    by_cases hx : x ∈ core R z
    · rw [piecewise_eq_of_mem _ _ _ hx,indicator_of_mem hx,indicator_of_mem (d.nested hx),
        diff ca cb,diff cb cc,add_sub_cancel,add_sub_cancel,(ea _ (Or.inl (subset_closure hx))).2]
    rw [piecewise_eq_of_notMem _ _ _ hx,indicator_of_notMem hx,add_zero]
    by_cases hy : x ∈ core S w
    · rw [piecewise_eq_of_mem _ _ _ hy,indicator_of_mem hy,diff cb cc,add_sub_cancel,
        (eb _ (Or.inl (Or.inl ⟨subset_closure hy,hx⟩))).2]
    rw [piecewise_eq_of_notMem _ _ _ hy,indicator_of_notMem hy,add_zero,(ec _ (Or.inl hy)).2]
  have int {Y : Space → Space} (c : ContDiff ℝ 1 Y) (k : HasCompactSupport Y) :
      Integrable (fieldDiv Y) :=
    integrable_fieldDiv c k.isCompact (fun _ h => image_eq_zero_of_notMem_tsupport h)
  have a := int cc kc
  have b := (int (cb.sub cc) (kb.sub kc)).indicator d.oo.measurableSet
  have c := (int (ca.sub cb) (ka.sub kb)).indicator d.oi.measurableSet
  rw [eq]
  refine ⟨(a.add b).add c,?_⟩
  refine (integral_add (a.add b) c).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add a b,integral_fieldDiv_eq_zero cc kc,integral_indicator d.oo.measurableSet,
    integral_indicator d.oi.measurableSet,
    core_div (W := fun x => B x - C x) d.outer d.oo d.co (cb.sub cc) (kb.sub kc) to',
    core_div (W := fun x => A x - B x) d.inner d.oi d.ci (ca.sub cb) (ka.sub kb) ti,
    zero_add,zero_add]

end PlasmaLean.Circular.Construction.Flow.Stress

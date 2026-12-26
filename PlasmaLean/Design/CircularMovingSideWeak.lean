/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTracePressure

/-! # Distributional solenoidality from separate one-sided fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Stress
open Fields Vacuum
open PolynomialField Design.RationalStellarator Forms Contract Rotation Harmonic Axis Control
open Set Filter Topology MeasureTheory PhaseData Fields.QSRank Metric
open scoped Classical

private theorem localize_side {F : Space → Space} {U K : Set Space} (op : IsOpen U) (ck : IsClosed K)
    (sm : ContDiffOn ℝ 1 F U) {ψ : Space → ℝ}
    (test : ContDiff ℝ 1 ψ) (cp : HasCompactSupport ψ) (sub : tsupport ψ ∩ K ⊆ U) :
    ∃ G : Space → Space, ContDiff ℝ 1 G ∧ HasCompactSupport G ∧
      ∀ x ∈ K, G x = ψ x • F x ∧
        ((x ∈ tsupport ψ → fieldDiv F x = 0) → fieldDiv G x = fderiv ℝ ψ x (F x)) := by
  let S := tsupport ψ ∩ K
  have hk : IsCompact S := cp.isCompact.inter_right ck
  obtain ⟨δ,pδ,hδ⟩ := hk.exists_cthickening_subset_open op sub
  obtain ⟨χ,smooth,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' pδ (half_lt_self pδ) S)
  have reg : ContDiff ℝ 1 (χ • F) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact (show ContDiff ℝ 1 χ by simpa using smooth).contDiffAt.smul
        (sm.contDiffAt (op.mem_nhds hx))
    · apply (contDiffAt_const (c := (0:Space))).congr_of_eventuallyEq
      filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds
        (show x ∈ (cthickening δ S)ᶜ from fun h => hx (hδ h))] with y hy
      have hχ : χ y = 0 := by
        by_contra h
        exact hy (thickening_subset_cthickening δ S (supp ▸ (show y ∈ Function.support χ from h)))
      simp [hχ]
  refine ⟨ψ • (χ • F),test.smul reg,cp.smul_right,?_⟩
  intro x hx
  constructor
  · by_cases h : x ∈ tsupport ψ
    · have one' := (one x).mp (show x ∈ cthickening (δ/2) S from
        self_subset_cthickening _ ⟨h,hx⟩)
      simp [one']
    · simp [image_eq_zero_of_notMem_tsupport h]
  intro zero
  have div := QSRank.fieldDiv_smul (test.differentiable one_ne_zero x)
    (reg.differentiable one_ne_zero x)
  change fieldDiv (fun y => ψ y • (χ • F) y) x = _
  rw [div,QSRank.along]
  by_cases h : x ∈ tsupport ψ
  · have eq : χ • F =ᶠ[𝓝 x] F := by
      have m : x ∈ thickening (δ/2) S :=
        mem_thickening_iff.mpr ⟨x,⟨h,hx⟩,by simpa using half_pos pδ⟩
      filter_upwards [isOpen_thickening.mem_nhds m] with y hy
      simp [(one y).mp (thickening_subset_cthickening _ _ hy)]
    have e : fieldDiv (χ • F) x = 0 := by
      rw [fieldDiv,eq.fderiv_eq]
      exact zero h
    rw [eq.eq_of_nhds,e,mul_zero,add_zero]
  · have z : ψ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds
    simp [z,fderiv_of_notMem_tsupport ℝ h]

variable {R z S w : ℝ → ℝ → ℝ} {U V W : Set Space} {F G H : Space → Space}

theorem weak_stack_side (d : StackDomains R z S w U V W)
    (ou : IsOpen U) (ov : IsOpen V) (ow : IsOpen W)
    (df : ContDiffOn ℝ 1 F U) (dg : ContDiffOn ℝ 1 G V) (dh : ContDiffOn ℝ 1 H W)
    (zf : ∀ x ∈ core R z, fieldDiv F x = 0) (zg : ∀ x ∈ core S w \ closure (core R z), fieldDiv G x = 0)
    (zh : ∀ x ∈ W \ closure (core S w), fieldDiv H x = 0)
    (ji : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = F (torusMap R z y) - G (torusMap R z y))
    (jo : ∀ y, ∃ v, fderiv ℝ (torusMap S w) y v = G (torusMap S w y) - H (torusMap S w y)) :
    WeakSolenoidal (core S w ∪ W) ((core R z).piecewise F ((core S w).piecewise G H)) := by
  intro ψ test cp sub
  have i := d.inner.periodicTorus.isCompact_range_torusMap.isClosed
  have o := d.outer.periodicTorus.isCompact_range_torusMap.isClosed
  obtain ⟨A,ca,ka,ea⟩ := localize_side ou (isClosed_closure.union i) df test cp
    (fun _ h => h.2.elim (fun m => d.first m) (fun m => (d.inside m).1))
  obtain ⟨B,cb,kb,eb⟩ := localize_side ov (((isClosed_closure.inter d.oi.isClosed_compl).union i).union o)
    dg test cp (fun _ h => h.2.elim (fun e => e.elim (fun m => d.middle m)
      (fun m => (d.inside m).2)) (fun m => (d.outside m).1))
  obtain ⟨C,cc,kc,ec⟩ := localize_side ow (d.oo.isClosed_compl.union o) dh test cp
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
  have eq : (fun x => fderiv ℝ ψ x ((core R z).piecewise F ((core S w).piecewise G H) x)) =ᵐ[volume]
      fieldDiv C + (core S w).indicator (fieldDiv (B-C)) +
      (core R z).indicator (fieldDiv (A-B)) := by
    filter_upwards [Persist.core_closure_ae d.inner,Persist.core_closure_ae d.outer]
      with x ix ox
    have diff {X Y : Space → Space} (a : ContDiff ℝ 1 X) (b : ContDiff ℝ 1 Y) :
        fieldDiv (X-Y) x = fieldDiv X x - fieldDiv Y x := by
      rw [fieldDiv,fieldDiv,fieldDiv,fderiv_sub (a.differentiable one_ne_zero x)
        (b.differentiable one_ne_zero x),divOp_sub]
    rw [Pi.add_apply,Pi.add_apply]
    by_cases hx : x ∈ core R z
    · rw [piecewise_eq_of_mem _ _ _ hx,indicator_of_mem hx,indicator_of_mem (d.nested hx),
        diff ca cb,diff cb cc,add_sub_cancel,add_sub_cancel,(ea _ (Or.inl (subset_closure hx))).2 (fun _ => zf x hx)]
    rw [piecewise_eq_of_notMem _ _ _ hx,indicator_of_notMem hx,add_zero]
    by_cases hy : x ∈ core S w
    · rw [piecewise_eq_of_mem _ _ _ hy,indicator_of_mem hy,diff cb cc,add_sub_cancel,
        (eb _ (Or.inl (Or.inl ⟨subset_closure hy,hx⟩))).2 (fun _ => zg x ⟨hy,fun m => hx (ix.mp m)⟩)]
    rw [piecewise_eq_of_notMem _ _ _ hy,indicator_of_notMem hy,add_zero,(ec _ (Or.inl hy)).2 (fun m =>
      zh x ⟨(sub m).resolve_left hy,fun h => hy (ox.mp h)⟩)]
  have int {Y : Space → Space} (c : ContDiff ℝ 1 Y) (k : HasCompactSupport Y) :
      Integrable (fieldDiv Y) :=
    integrable_fieldDiv c k.isCompact (fun _ h => image_eq_zero_of_notMem_tsupport h)
  have a := int cc kc
  have b := (int (cb.sub cc) (kb.sub kc)).indicator d.oo.measurableSet
  have c := (int (ca.sub cb) (ka.sub kb)).indicator d.oi.measurableSet
  refine ⟨((a.add b).add c).congr eq.symm,(integral_congr_ae eq).trans ?_⟩
  refine (integral_add (a.add b) c).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add a b,integral_fieldDiv_eq_zero cc kc,integral_indicator d.oo.measurableSet,
    integral_indicator d.oi.measurableSet,
    core_div (W := fun x => B x - C x) d.outer d.oo d.co (cb.sub cc) (kb.sub kc) to',
    core_div (W := fun x => A x - B x) d.inner d.oi d.ci (ca.sub cb) (ka.sub kb) ti,
    zero_add,zero_add]

end PlasmaLean.Circular.Construction.Flow.Stress

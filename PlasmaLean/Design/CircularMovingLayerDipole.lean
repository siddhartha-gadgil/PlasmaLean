/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingLayer

/-! # Weighted dipole layers with compact source parameters -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Fields Set Filter Topology MeasureTheory
open scoped ContDiff

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
  {K J : Set Space} [CompactSpace ↥K] [CompactSpace ↥J] {n : ℕ}
  {μ : ℝ} {V : Submodule ℝ (Jet K n)}

private abbrev Parameters := Space × Space × Space

private theorem dipole_joint (μ : ℝ) (p : Parameters) {x : Space} (ne : x ≠ p.1) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun a : Parameters => dipole μ a.1 a.2.1 a.2.2)) (p,x) := by
  have hi : ContDiffAt ℝ ∞ (fderiv ℝ inverseCube) (x-p.1) :=
    (inverseCube_contDiffOn.contDiffAt (isOpen_ne.mem_nhds (sub_ne_zero.mpr ne))).fderiv_right
      (by simp)
  have d : ContDiff ℝ ∞ (fun q : Parameters × Space => q.2 - q.1.1) := by fun_prop
  have k : ContDiff ℝ ∞ (fun q : Parameters × Space => crossBilinear q.1.2.1 q.1.2.2) :=
    (crossBilinear.contDiff.comp (by fun_prop : ContDiff ℝ ∞
      (fun q : Parameters × Space => q.1.2.1))).clm_apply (by fun_prop)
  apply ((contDiffAt_const (c := -μ/4)).smul
    ((hi.comp (p,x) d.contDiffAt).clm_apply k.contDiffAt)).congr_of_eventuallyEq
  filter_upwards [d.continuous.continuousAt.eventually_ne (x := (p,x)) (sub_ne_zero.mpr ne)]
    with q hq
  exact dipole_value μ _ _ _ (sub_ne_zero.mp hq)

variable [TopologicalSpace Z] [OpensMeasurableSpace Z] [CompactSpace Z] [IsFiniteMeasure ν]

private theorem compact_integrable {E : Type} [NormedAddCommGroup E] {g : Z → E}
    (cg : Continuous g) : Integrable g ν :=
  cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem include_integral {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F) {g : Z → E} (cg : Continuous g) :
    L (∫ z, g z ∂ν) = ∫ z, L (g z) ∂ν :=
  (L.integral_comp_comm (compact_integrable cg)).symm

theorem dipole_layer (incl : loopSpan K n μ ≤ V) (cl : IsClosed (V : Set (Jet K n)))
    (sub : K ⊆ interior J) (p : Z → Frame K)
    (off : ∀ z, (p z).centre ∉ J)
    (cc : Continuous (fun z => (p z).centre))
    (cu : Continuous (fun z => (p z).u)) (cv : Continuous (fun z => (p z).v))
    {a : Z → ℝ} (ca : Continuous a) {H : Space → Space}
    (eq : EqOn H (fun x => ∫ z, a z • dipole μ (p z).centre (p z).u (p z).v x ∂ν)
      (interior J)) :
    (∀ x ∈ K, ContDiffAt ℝ ∞ H x) ∧
    jet K n H = ((∫ z, a z • dipoleJet incl (p z) ∂ν : V) : Jet K n) := by
  let : CompleteSpace V := cl.completeSpace_coe
  let y : Z → Parameters := fun z => ((p z).centre,(p z).u,(p z).v)
  have cy : Continuous y := cc.prodMk (cu.prodMk cv)
  let f := fun z => dipole μ (p z).centre (p z).u (p z).v
  have cj (n : ℕ) (S : Set Space) [CompactSpace ↥S] (ss : S ⊆ J) :
      Continuous (fun z => jet S n (f z)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (jet_continuous (K := S) (a := y z)
      (f := fun a : Parameters => dipole μ a.1 a.2.1 a.2.2) n
      (fun x hx => dipole_joint μ (y z) (fun e => off z ((show x = (p z).centre from e) ▸ ss hx)))).comp cy.continuousAt
  have sj (z) (x) (hx : x ∈ J) : ContDiffAt ℝ ∞ (f z) x :=
    (dipole_joint μ (y z) (x := x) (fun e => off z ((show x = (p z).centre from e) ▸ hx))).comp x
      (contDiffAt_const.prodMk contDiffAt_id)
  have sk (z) (x) (hx : x ∈ K) := sj z x (interior_subset (sub hx))
  have ci : Continuous (fun z => a z • dipoleJet incl (p z)) :=
    ca.smul ((cj n K (sub.trans interior_subset)).subtype_mk (fun z => dipole_mem incl (p z)))
  have ij (n : ℕ) := compact_integrable (ν := ν) (E := Jet J n) (g := fun z => a z • jet J n (f z)) (ca.smul (cj n J (Subset.refl J)))
  have eJ (n : ℕ) : (fun z => jet J n (fun x => a z • f z x)) = (fun z => a z • jet J n (f z)) :=
    funext fun z => jet_smul n (sj z) (a z)
  simp_rw [← eJ] at ij
  refine ⟨fun x hx => layer_smooth (f := fun z x => a z • f z x)
    (fun z x hx => (contDiffAt_const (c := a z)).smul (sj z x hx)) ij eq x (sub hx),?_⟩
  have e := (layer_jet (f := fun z x => a z • f z x) sub
    (fun z x hx => (contDiffAt_const (c := a z)).smul (sj z x hx)) (ij n) eq).2
  change jet K n H = V.subtypeL (∫ z, a z • dipoleJet incl (p z) ∂ν)
  erw [e,include_integral (E := V) (F := Jet K n) V.subtypeL ci]
  exact integral_congr_ae (Eventually.of_forall fun z => jet_smul n (sk z) (a z))

/-- The layer assumption of `sheet_to_filaments` follows from a pointwise field
representation on an open neighborhood of the compact observation set. -/
theorem filament_layer (incl : loopSpan K n μ ≤ V) (cl : IsClosed (V : Set (Jet K n)))
    {m : ℝ → Space} (mer : LoopOK K m) (p : Z → Frame K)
    (cc : Continuous (fun z => (p z).centre))
    (cu : Continuous (fun z => (p z).u)) (cv : Continuous (fun z => (p z).v))
    {a : Z → ℝ} (ca : Continuous a) {b₀ : ℝ} {H : Space → Space}
    {h : V} (hh : (h : Jet K n) = jet K n H)
    {U : Set Space} (op : IsOpen U) (sub : K ⊆ U)
    (eq : EqOn H (fun x => b₀ • filamentField μ 1 m 0 (2*Real.pi) x +
      ∫ z, a z • dipole μ (p z).centre (p z).u (p z).v x ∂ν) U) :
    h = b₀ • unitJet incl mer + ∫ z, a z • dipoleJet incl (p z) ∂ν := by
  have ck : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have cs := (isCompact_range cc).isClosed
  obtain ⟨δ,pd,ss⟩ := ck.exists_cthickening_subset_open (op.inter cs.isOpen_compl)
    (fun x hx => ⟨sub hx, fun ⟨z,e⟩ => (p z).outside ((show x = (p z).centre from e.symm) ▸ hx)⟩)
  let J := Metric.cthickening δ K
  let : CompactSpace ↥J := isCompact_iff_compactSpace.mp ck.cthickening
  have sj : K ⊆ interior J :=
    (Metric.self_subset_thickening pd K).trans (interior_maximal
      (Metric.thickening_subset_cthickening δ K) Metric.isOpen_thickening)
  let G := filamentField μ 1 m 0 (2*Real.pi)
  have e := dipole_layer (ν := ν) incl cl sj p (fun z hz => (ss hz).2 ⟨z,rfl⟩) cc cu cv ca
    (H := H - b₀ • G) (by
      intro x hx
      change H x - b₀ • G x = _
      rw [eq (ss (interior_subset hx)).1]
      exact add_sub_cancel_left _ _)
  have smooth (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ H x := by
    have sm : ContDiffAt ℝ ∞ (b₀ • G) x :=
      (contDiffAt_const (c := b₀)).smul (mer.smooth μ 1 x hx)
    simpa using (e.1 x hx).add sm
  apply Subtype.ext
  change (h : Jet K n) = b₀ • jet K n G + ((∫ z, a z • dipoleJet incl (p z) ∂ν : V) : Jet K n)
  rw [hh,← e.2,← jet_smul n (mer.smooth μ 1)]
  symm
  apply eq_sub_iff_add_eq'.mp
  funext i
  apply ContinuousMap.ext
  intro x
  have sm (y) (hy : y ∈ K) : ContDiffAt ℝ ∞ (b₀ • G) y :=
    (contDiffAt_const (c := b₀)).smul (mer.smooth μ 1 y hy)
  change jet K n (H - b₀ • G) i x = jet K n H i x - jet K n (b₀ • G) i x
  rw [jet_apply (f := H - b₀ • G) (fun y hy => (smooth y hy).sub (sm y hy)), jet_apply smooth, jet_apply sm]
  exact iteratedFDeriv_sub_apply ((smooth x x.property).of_le (by simp))
    ((sm x x.property).of_le (by simp))

end PlasmaLean.Circular.CoilControl

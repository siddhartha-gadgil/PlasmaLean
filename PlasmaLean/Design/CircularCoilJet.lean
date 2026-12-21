/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.BiotSavart
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.ContinuousMap.Compact

/-! # Finite spatial jets in the uniform norm on a compact observation set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl

open Fields Set Filter Topology
open scoped ContDiff

abbrev Jet (K : Set Space) (n : ℕ) :=
  ∀ i : Fin (n+1), C(↥K, Space [×i.val]→L[ℝ] Space)

def jet (K : Set Space) (n : ℕ) (f : Space → Space) : Jet K n := by
  classical
  exact fun i => if h : ∀ x ∈ K, ContDiffAt ℝ (i.val : ℕ∞ω) f x then
    ⟨fun x => iteratedFDeriv ℝ i.val f x, continuous_iff_continuousAt.mpr fun x =>
      ((h x x.property).continuousAt_iteratedFDeriv le_rfl).comp
        continuous_subtype_val.continuousAt⟩ else 0

private theorem jet_at_order {K : Set Space} {n : ℕ} {f : Space → Space}
    (i : Fin (n+1)) (h : ∀ x ∈ K, ContDiffAt ℝ (i.val : ℕ∞ω) f x) (x : ↥K) :
    jet K n f i x = iteratedFDeriv ℝ i.val f x := by
  unfold jet
  rw [dite_eq_left h]
  rfl

theorem jet_apply {K : Set Space} {n : ℕ} {f : Space → Space}
    (h : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (i : Fin (n+1)) (x : ↥K) :
    jet K n f i x = iteratedFDeriv ℝ i.val f x :=
  jet_at_order i (fun y hy => (h y hy).of_le (by simp)) x

theorem jet_smul {K : Set Space} (n : ℕ) {f : Space → Space}
    (h : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (a : ℝ) :
    jet K n (fun x => a • f x) = a • jet K n f := by
  funext i
  apply ContinuousMap.ext
  intro x
  change jet K n (fun x => a • f x) i x = a • jet K n f i x
  rw [jet_apply (f := fun x => a • f x) (fun y hy => (contDiffAt_const (c := a)).smul (h y hy)), jet_apply h]
  exact iteratedFDeriv_const_smul_apply (a := a) (i := i.val) ((h x x.property).of_le (by simp))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem slices {f : E → Space → Space} {p : E × Space}
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) p) (i : ℕ) :
    ContDiffAt ℝ ∞ (fun q : E × Space => iteratedFDeriv ℝ i (f q.1) q.2) p := by
  induction i with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ Space Space).symm.contDiff.contDiffAt.comp p h
  | succ i ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    apply (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => Space)
      Space).symm.contDiff.contDiffAt.comp p
    apply ContDiffAt.fderiv (f := fun q : E × Space => iteratedFDeriv ℝ i (f q.1))
      (g := Prod.snd) (n := ∞) _ contDiffAt_snd (by simp)
    exact ih.comp (p,p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)

/-- Compactness makes the local order bounds and the accuracy uniform in x. -/
theorem jet_continuous {K : Set Space} [CompactSpace ↥K] (n : ℕ)
    {f : E → Space → Space} {a : E}
    (h : ∀ x ∈ K, ContDiffAt ℝ ∞ (Function.uncurry f) (a,x)) :
    ContinuousAt (fun y => jet K n (f y)) a := by
  rw [continuousAt_pi]
  intro i
  refine (Metric.tendsto_nhds (u := fun y => jet K n (f y) i) (f := 𝓝 a) (a := jet K n (f a) i)).mpr ?_
  intro ε pos
  let G := fun q : E × Space => iteratedFDeriv ℝ i.val (f q.1) q.2
  let A := {q : E × Space | ContDiffAt ℝ (i.val : ℕ∞ω) (Function.uncurry f) q ∧
    dist (G q) (G (a,q.2)) < ε}
  have sub : ({a} : Set E) ×ˢ K ⊆ interior A := by
    rintro ⟨y,x⟩ ⟨hy,hx⟩
    change y = a at hy
    subst y
    apply mem_interior_iff_mem_nhds.mpr
    have c : ContinuousAt G (a,x) := (slices (h x hx) i.val).continuousAt
    have d : ContinuousAt (fun q : E × Space => G (a,q.2)) (a,x) :=
      c.comp (x := (a,x)) (g := G) (f := fun q : E × Space => (a,q.2)) (continuousAt_const.prodMk_nhds continuousAt_snd)
    exact (((h x hx).of_le (by simp : (i.val : ℕ∞ω) ≤ ∞)).eventually
      (by simp)).and ((c.dist d).eventually (gt_mem_nhds (by simpa using pos)))
  obtain ⟨u,v,ou,_,au,kv,inc⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_iff_compactSpace.mpr (by infer_instance)) isOpen_interior sub
  filter_upwards [ou.mem_nhds (au (mem_singleton a))] with y hy
  have loc (x : Space) (hx : x ∈ K) : (y,x) ∈ A := interior_subset (inc ⟨hy,kv hx⟩)
  have cy (x) (hx : x ∈ K) : ContDiffAt ℝ (i.val : ℕ∞ω) (f y) x :=
    (loc x hx).1.comp x (contDiffAt_const.prodMk contDiffAt_id)
  rw [ContinuousMap.dist_lt_iff pos]
  intro x
  rw [jet_at_order i cy, jet_apply (f := f a) (fun z hz =>
    (h z hz).comp z (contDiffAt_const.prodMk contDiffAt_id))]
  exact (loc x x.property).2

end PlasmaLean.Circular.CoilControl

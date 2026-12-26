/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphDomains

/-! # Higher regularity for simultaneous ambient graph motion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
variable (i o : CurvedFace) {s : ℕ}

open Metric
open scoped ContDiff

/-- On the constant part of the normal collar the extension is exactly the
prescribed trace composed with the inverse normal coordinates. Localizing
there preserves every derivative available for the trace. -/
private theorem refine_extension {n : ℕ} (D : ScalarModes →ₗ[ℝ] (Space → Space))
    (g : ScalarModes →ₗ[ℝ] (Plane → Space))
    (cg : ContDiff ℝ n (fun p : ScalarModes × Plane => g p.1 p.2))
    {d : ℝ} (pd : 0 < d) (lift : ∀ t r, |r| ≤ d/2 → ∀ q, D t (i.tube (r,q)) = g t q) :
    ∃ F : ScalarModes →ₗ[ℝ] (Space → Space),
      ContDiff ℝ n (fun p : ScalarModes × Space => F p.1 p.2) ∧
      (∀ t x, D t x = 0 → F t x = 0) ∧ ∀ t q, F t (i.toTestFace.map q) = g t q := by
  let S := range i.toTestFace.map
  have cp : IsCompact S := i.emb.periodicTorus.isCompact_range_torusMap
  let U := {x : Space | ∀ t, ContDiffAt ℝ n (Function.uncurry D) (t,x)}
  have inc : S ⊆ interior U := by
    rintro _ ⟨q,rfl⟩
    obtain ⟨P,an,left,right,_⟩ := i.tube_inverse q
    have base : P (i.toTestFace.map q) = (0,q) := by
      simpa [tube,ray] using left.self_of_nhds
    have small : ∀ᶠ y in 𝓝 (i.toTestFace.map q), |(P y).1| < d/2 :=
      an.continuousAt.fst.abs.eventually (gt_mem_nhds (by simpa [base] using half_pos pd))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [an.eventually_analyticAt,(small.and right).eventually_nhds] with x hx hm
    intro t
    have c : ContDiffAt ℝ n (fun p : ScalarModes × Space => P p.2) (t,x) :=
      hx.contDiffAt.comp _ contDiffAt_snd
    apply (cg.contDiffAt.comp (t,x) (contDiffAt_fst.prodMk c.snd)).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually hm] with p hp
    exact (congrArg (D p.1) hp.2.symm).trans (lift p.1 _ hp.1.le _)
  obtain ⟨δ,pos,hδ⟩ := cp.exists_cthickening_subset_open isOpen_interior inc
  obtain ⟨χ,cχ,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := n)
    isOpen_thickening cp.isClosed (self_subset_thickening pos S)
  have sub : tsupport χ ⊆ U := by
    unfold tsupport
    rw [supp]
    exact (closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening).trans
      (hδ.trans interior_subset)
  let F : ScalarModes →ₗ[ℝ] (Space → Space) :=
    { toFun := fun t x => χ x • D t x
      map_add' := by intros; ext1; simp [smul_add]
      map_smul' := by intro a t; ext1; simp [smul_comm a] }
  refine ⟨F,contDiff_iff_contDiffAt.mpr ?_,fun t x eq => by simp [F,eq],?_⟩
  · rintro ⟨t,x⟩
    by_cases h : x ∈ U
    · exact ((show ContDiff ℝ n χ by simpa using cχ).contDiffAt.comp _ contDiffAt_snd).smul (h t)
    apply (show ContDiffAt ℝ n (fun _ => (0:Space)) (t,x) from contDiffAt_const).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (notMem_tsupport_iff_eventuallyEq.mp
      (show x ∉ tsupport χ from fun m => h (sub m)))] with p hp
    simp [F,show χ p.2 = 0 from hp]
  · intro t q
    have h : χ (i.toTestFace.map q) = 1 := (one _).mp (mem_range_self q)
    simpa [F,h,tube,ray] using lift t 0 (by simpa using (half_pos pd).le) q

/-- Meridional graph changes depend linearly on the Fourier amplitudes and
extend jointly in the amplitudes and ambient coordinates. -/
theorem graph_extension_order {n : ℕ} (hn : 2 ≤ n) (hs : n + 4 ≤ s) (pos : ∀ a b, 0 < i.R a b)
    {K : Set Space} (ck : IsClosed K) (off : Disjoint K (range i.toTestFace.map)) :
    ∃ (D : ScalarModes →ₗ[ℝ] (Space → Space)) (L : Set Space),
      IsCompact L ∧ Disjoint K L ∧ ContDiff ℝ n (fun p : ScalarModes × Space => D p.1 p.2) ∧
      (∀ x y, y ∉ L → D x y = 0) ∧
      ∀ x q, D x (i.toTestFace.map q) = synthesis s x q • i.meridional q := by
  have hs' : 4 ≤ s := by omega
  let g : ScalarModes →ₗ[ℝ] (Plane → Space) :=
    { toFun := fun x q => synthesis s x q • i.meridional q
      map_add' := by
        intro x y
        funext q
        change evaluate hs' q (x+y) • i.meridional q =
          evaluate hs' q x • i.meridional q + evaluate hs' q y • i.meridional q
        rw [map_add,add_smul]
      map_smul' := by
        intro c x
        funext q
        change evaluate hs' q (c • x) • i.meridional q =
          c • (evaluate hs' q x • i.meridional q)
        rw [map_smul,smul_assoc] }
  have cg : ContDiff ℝ n (fun p : ScalarModes × Plane => g p.1 p.2) :=
    (synthesis_joint (m := n) hs).smul ((i.meridional_smooth pos).comp contDiff_snd)
  have pg (x : ScalarModes) (a b : ℝ) : g x (a+2*π,b) = g x (a,b) := by
    simp [g,(synthesis_periodic (s := s) x).first,i.meridional_first]
  have qg (x : ScalarModes) (a b : ℝ) : g x (a,b+2*π) = g x (a,b) := by
    simp [g,(synthesis_periodic (s := s) x).second,i.meridional_second]
  obtain ⟨D,d,pd,_,dis,_,fixed,lift⟩ := i.graph_extension_band g
    (cg.of_le (by exact_mod_cast hn)) pg qg ck off one_pos
  obtain ⟨F,c,e,r⟩ := i.refine_extension D g cg pd lift
  exact ⟨F,i.tube '' cellBand d,(compact_cellBand d).image
    (i.tube_analytic i.normal_analytic).continuous,dis,c,
    fun t y hy => e t y (fixed t y hy),r⟩

/-- Both disjoint graph extensions retain joint differentiability of order n. -/
theorem pair_extension_order {n : ℕ} (hn : 2 ≤ n) (hs : n + 4 ≤ s) (pi : ∀ a b, 0 < i.R a b)
    (po : ∀ a b, 0 < o.R a b) {A : Set Space} (ca : IsClosed A)
    (ai : Disjoint A (range i.toTestFace.map)) (ao : Disjoint A (range o.toTestFace.map))
    (sep : Disjoint (range i.toTestFace.map) (range o.toTestFace.map)) :
    ∃ (D : SurfacePair →ₗ[ℝ] (Space → Space)) (L : Set Space),
      IsCompact L ∧ Disjoint A L ∧ ContDiff ℝ n (fun p : SurfacePair × Space => D p.1 p.2) ∧
      (∀ x y, y ∉ L → D x y = 0) ∧
      ∀ x q, (i.toTestFace.map q + D x (i.toTestFace.map q) = i.chart (synthesis s x.1) q) ∧
        (o.toTestFace.map q + D x (o.toTestFace.map q) = o.chart (synthesis s x.2) q) := by
  have ci : IsClosed (range i.toTestFace.map) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed
  have co : IsClosed (range o.toTestFace.map) :=
    o.emb.periodicTorus.isCompact_range_torusMap.isClosed
  obtain ⟨F,L,cL,dL,f,fl,fi⟩ := i.graph_extension_order hn hs pi (ca.union co)
    (disjoint_union_left.mpr ⟨ai,sep.symm⟩)
  obtain ⟨G,M,cM,dM,g,gm,go⟩ := o.graph_extension_order hn hs po (ca.union ci)
    (disjoint_union_left.mpr ⟨ao,sep⟩)
  let D : SurfacePair →ₗ[ℝ] (Space → Space) :=
    F.comp (LinearMap.fst _ _ _) + G.comp (LinearMap.snd _ _ _)
  refine ⟨D,L ∪ M,cL.union cM,disjoint_union_right.mpr
    ⟨(disjoint_union_left.mp dL).1,(disjoint_union_left.mp dM).1⟩,?_,?_,?_⟩
  · exact (f.comp ((contDiff_fst.fst).prodMk contDiff_snd)).add
      (g.comp ((contDiff_fst.snd).prodMk contDiff_snd))
  · intro x y hy
    change F x.1 y + G x.2 y = _
    rw [fl _ _ (fun h => hy (.inl h)),gm _ _ (fun h => hy (.inr h)),add_zero]
  · intro x q
    have a := (disjoint_left.mp dL) (.inr (mem_range_self q))
    have b := (disjoint_left.mp dM) (.inr (mem_range_self q))
    simp [D,fl _ _ a,gm _ _ b,fi,go,chart,velocity]

/-- A single graph extension with joint C² and spatial Cⁿ regularity. -/
theorem graph_extension_spatial {n : ℕ} (hn : 2 ≤ n) (hs : n + 4 ≤ s) (pos : ∀ a b, 0 < i.R a b)
    {K : Set Space} (ck : IsClosed K) (off : Disjoint K (range i.toTestFace.map)) :
    ∃ (D : ScalarModes →ₗ[ℝ] (Space → Space)) (L : Set Space),
      IsCompact L ∧ Disjoint K L ∧ ContDiff ℝ 2 (fun p : ScalarModes × Space => D p.1 p.2) ∧
      (∀ x, ContDiff ℝ n (D x)) ∧ (∀ x y, y ∉ L → D x y = 0) ∧
      ∀ x q, D x (i.toTestFace.map q) = synthesis s x q • i.meridional q := by
  obtain ⟨D,L,c,d,sm,z,e⟩ := i.graph_extension_order hn hs pos ck off
  exact ⟨D,L,c,d,sm.of_le (by exact_mod_cast hn),
    fun x => sm.comp (contDiff_const.prodMk contDiff_id),z,e⟩

/-- The simultaneous extension with joint C² and spatial Cⁿ regularity. -/
theorem pair_extension_spatial {n : ℕ} (hn : 2 ≤ n) (hs : n + 4 ≤ s) (pi : ∀ a b, 0 < i.R a b)
    (po : ∀ a b, 0 < o.R a b) {A : Set Space} (ca : IsClosed A)
    (ai : Disjoint A (range i.toTestFace.map)) (ao : Disjoint A (range o.toTestFace.map))
    (sep : Disjoint (range i.toTestFace.map) (range o.toTestFace.map)) :
    ∃ (D : SurfacePair →ₗ[ℝ] (Space → Space)) (L : Set Space),
      IsCompact L ∧ Disjoint A L ∧ ContDiff ℝ 2 (fun p : SurfacePair × Space => D p.1 p.2) ∧
      (∀ x, ContDiff ℝ n (D x)) ∧ (∀ x y, y ∉ L → D x y = 0) ∧
      ∀ x q, (i.toTestFace.map q + D x (i.toTestFace.map q) = i.chart (synthesis s x.1) q) ∧
        (o.toTestFace.map q + D x (o.toTestFace.map q) = o.chart (synthesis s x.2) q) := by
  obtain ⟨D,L,c,d,sm,z,e⟩ := i.pair_extension_order o hn hs pi po ca ai ao sep
  exact ⟨D,L,c,d,sm.of_le (by exact_mod_cast hn),
    fun x => sm.comp (contDiff_const.prodMk contDiff_id),z,e⟩

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow

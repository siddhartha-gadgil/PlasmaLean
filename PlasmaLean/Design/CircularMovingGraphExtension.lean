/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingAngularTranslation
public import PlasmaLean.Design.CircularMovingMeridionalGraph
public import PlasmaLean.Design.CircularMovingSynthesisJoint

/-! # Linear ambient extensions of graph displacements -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open Filter Topology Metric
open scoped ContDiff

namespace CurvedFace
open Frequency
variable (i : CurvedFace)

private def graphPatch (a : ℝ) := {x : Space | ∃ D : Space → BoxPoint,
  AnalyticAt ℝ D x ∧ ∀ᶠ y in 𝓝 x, |(D y).1| < a ∧ i.tube (D y) = y}

private theorem graphPatch_contains {a : ℝ} (pa : 0 < a) :
    range i.toTestFace.map ⊆ interior (i.graphPatch a) := by
  rintro _ ⟨q,rfl⟩
  obtain ⟨D,an,left,right,_⟩ := i.tube_inverse q
  have base : D (i.toTestFace.map q) = (0,q) := by
    simpa [tube,ray] using left.self_of_nhds
  have small : ∀ᶠ y in 𝓝 (i.toTestFace.map q), |(D y).1| < a :=
    an.continuousAt.fst.abs.eventually (gt_mem_nhds (by simpa [base] using pa))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [an.eventually_analyticAt,(small.and right).eventually_nhds] with x hx hm
  exact ⟨D,hx,hm⟩

/-- A linear family of jointly twice differentiable periodic surface
displacements extends to space in an arbitrarily thin normal collar. -/
theorem graph_extension_band (g : ScalarModes →ₗ[ℝ] (Plane → Space))
    (cg : ContDiff ℝ 2 (fun p : ScalarModes × Plane => g p.1 p.2))
    (pg : ∀ x a b, g x (a+2*π,b) = g x (a,b))
    (qg : ∀ x a b, g x (a,b+2*π) = g x (a,b))
    {K : Set Space} (ck : IsClosed K) (off : Disjoint K (range i.toTestFace.map))
    {ε : ℝ} (pe : 0 < ε) :
    ∃ (D : ScalarModes →ₗ[ℝ] (Space → Space)) (d : ℝ), 0 < d ∧ d < ε ∧
      Disjoint K (i.tube '' cellBand d) ∧
      ContDiff ℝ 2 (fun p : ScalarModes × Space => D p.1 p.2) ∧
      (∀ x y, y ∉ i.tube '' cellBand d → D x y = 0) ∧
      ∀ x r, |r| ≤ d/2 → ∀ q, D x (i.tube (r,q)) = g x q := by
  classical
  obtain ⟨a,pa,sep⟩ := i.tube_separated
  have inc : range i.toTestFace.map ⊆ Kᶜ ∩ interior (i.graphPatch a) :=
    subset_inter (disjoint_left.mp off.symm) (i.graphPatch_contains pa)
  obtain ⟨b,pb,near⟩ := i.small_strip (ck.isOpen_compl.inter isOpen_interior) inc
  let d := min (ε/2) (min (a/2) b)
  have pd : 0 < d := lt_min (half_pos pe) (lt_min (half_pos pa) pb)
  have de : d < ε := (min_le_left _ _).trans_lt (half_lt_self pe)
  have da : d < a := (min_le_right _ _).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self pa))
  have db : d ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  let L := i.tube '' cellBand d
  have cp : IsCompact L := (compact_cellBand d).image (i.tube_analytic i.normal_analytic).continuous
  have sub : L ⊆ Kᶜ ∩ interior (i.graphPatch a) := by
    rintro _ ⟨⟨r,q⟩,⟨hr,_⟩,rfl⟩
    exact near r ((abs_le.mpr hr).trans db) q
  let χ : ContDiffBump (0:ℝ) := ⟨d/2,d,half_pos pd,half_lt_self pd⟩
  let T := fun (t : ScalarModes) (p : BoxPoint) => χ p.1 • g t p.2
  let Has := fun x => ∃ p : BoxPoint, |p.1| < a ∧ i.tube p = x
  let F := fun (t : ScalarModes) (x : Space) => if h : Has x then T t h.choose else 0
  have ev (t : ScalarModes) (p : BoxPoint) (hp : |p.1| < a) : F t (i.tube p) = T t p := by
    have h : Has (i.tube p) := ⟨p,hp,rfl⟩
    rw [show F t (i.tube p) = T t h.choose by simp [F,h]]
    obtain ⟨hr,hq⟩ := sep _ _ h.choose_spec.1 hp h.choose.2 p.2 h.choose_spec.2
    have same {v w : Plane} (eq : i.toTestFace.map v = i.toTestFace.map w) :
        g t v = g t w := by
      obtain ⟨m,n,rfl⟩ := i.emb.injective v w eq
      exact (periodic_add_int (f := g t) (by rintro ⟨u,w⟩; simpa using pg t u w)
        (by rintro ⟨u,w⟩; simpa using qg t u w) v m n).symm
    unfold T
    rw [hr,same hq]
  have fixed (t x) (hx : x ∉ L) : F t x = 0 := by
    by_cases h : Has x
    · obtain ⟨⟨r,q⟩,hr,rfl⟩ := h
      have z : χ r = 0 := by
        by_contra nz
        have m : r ∈ ball (0:ℝ) d := χ.support_eq ▸ (show r ∈ Function.support χ from nz)
        obtain ⟨p,hp,hq⟩ := i.tube_cell r q
        rw [mem_ball,Real.dist_eq,sub_zero] at m
        exact hx ⟨(r,p),⟨abs_le.mp m.le,hp⟩,hq⟩
      rw [ev t _ hr]
      simp [T,z]
    simp [F,h]
  have smooth : ContDiff ℝ 2 (Function.uncurry F) := by
    apply contDiff_iff_contDiffAt.mpr
    rintro ⟨t,x⟩
    by_cases hx : x ∈ L
    · obtain ⟨D,an,localD⟩ := (show x ∈ i.graphPatch a from interior_subset (sub hx).2)
      have cd : ContDiffAt ℝ 2 (fun p : ScalarModes × Space => D p.2) (t,x) :=
        an.contDiffAt.comp _ contDiffAt_snd
      have cχ : ContDiff ℝ 2 χ := χ.contDiff
      have ct : ContDiffAt ℝ 2 (fun p : ScalarModes × Space => T p.1 (D p.2)) (t,x) :=
        (cχ.contDiffAt.comp _ cd.fst).smul (cg.contDiffAt.comp _ (contDiffAt_fst.prodMk cd.snd))
      apply ct.congr_of_eventuallyEq
      filter_upwards [continuousAt_snd.eventually localD] with p hp
      change F p.1 p.2 = T p.1 (D p.2)
      exact (congrArg (F p.1) hp.2.symm).trans (ev p.1 _ hp.1)
    · apply (show ContDiffAt ℝ 2 (fun _ => (0:Space)) (t,x) from contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [continuousAt_snd.eventually (cp.isClosed.isOpen_compl.mem_nhds hx)]
        with p hp
      exact fixed _ _ hp
  let D : ScalarModes →ₗ[ℝ] (Space → Space) :=
    { toFun := F
      map_add' := by
        intro t u
        funext x
        by_cases hx : Has x <;> simp [F,T,hx,smul_add]
      map_smul' := by
        intro c t
        funext x
        by_cases hx : Has x <;> simp [F,T,hx,smul_comm c] }
  refine ⟨D,d,pd,de,disjoint_left.mpr (fun _ hk hl => (sub hl).1 hk),smooth,fixed,?_⟩
  intro t r hr q
  have h : χ r = 1 := χ.one_of_mem_closedBall (by simpa [mem_closedBall,Real.dist_eq,χ] using hr)
  change F t (i.tube (r,q)) = _
  rw [ev t _ (hr.trans_lt ((half_lt_self pd).trans da))]
  simp [T,h]

/-- Meridional graph changes depend linearly on the Fourier amplitudes and
extend jointly in the amplitudes and ambient coordinates. -/
theorem graph_extension {s : ℕ} (hs : 6 ≤ s) (pos : ∀ a b, 0 < i.R a b)
    {K : Set Space} (ck : IsClosed K) (off : Disjoint K (range i.toTestFace.map)) :
    ∃ (D : ScalarModes →ₗ[ℝ] (Space → Space)) (L : Set Space),
      IsCompact L ∧ Disjoint K L ∧ ContDiff ℝ 2 (fun p : ScalarModes × Space => D p.1 p.2) ∧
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
  have cg : ContDiff ℝ 2 (fun p : ScalarModes × Plane => g p.1 p.2) :=
    (synthesis_joint (m := 2) hs).smul ((i.meridional_smooth pos).comp contDiff_snd)
  have pg (x : ScalarModes) (a b : ℝ) : g x (a+2*π,b) = g x (a,b) := by
    simp [g,(synthesis_periodic (s := s) x).first,i.meridional_first]
  have qg (x : ScalarModes) (a b : ℝ) : g x (a,b+2*π) = g x (a,b) := by
    simp [g,(synthesis_periodic (s := s) x).second,i.meridional_second]
  obtain ⟨D,d,pd,_,dis,smooth,fixed,lift⟩ := i.graph_extension_band g cg pg qg ck off one_pos
  refine ⟨D,i.tube '' cellBand d,(compact_cellBand d).image
    (i.tube_analytic i.normal_analytic).continuous,dis,smooth,fixed,fun x q => ?_⟩
  simpa [tube,ray,g] using lift x 0 (by simpa using (half_pos pd).le) q

end CurvedFace
end PlasmaLean.Circular.Construction.Flow.Persist

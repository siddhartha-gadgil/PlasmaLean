/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMovedNormal
public import PlasmaLean.Design.CircularMovingSmoothLiftBundle

/-! # A damped extension in the true normal direction -/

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

theorem normalA (a b : ℝ) : i.N (a+2*π,b) = i.N (a,b) := by
  simpa using GraphMetric.normal_descends i _ _ (i.emb.periodicTorus.torusMap_add_θ (a,b))

theorem normalB (a b : ℝ) : i.N (a,b+2*π) = i.N (a,b) := by
  simpa using GraphMetric.normal_descends i _ _ (i.emb.periodicTorus.torusMap_add_φ (a,b))

/-- We work first with the inward unit normal. Negating the two input
heights gives the usual outward convention on both surfaces. -/
def normalChart (f : Label) : Map3 := fun q => i.toTestFace.map q + f q • i.N q

theorem normalChart_zero : i.normalChart (synthesis 19 0) = i.toTestFace.map := by
  funext q
  simp [normalChart,← evaluate_apply (s := 19) (by norm_num) q]

/-- The collar has a larger tubular neighbourhood with analytic local
inverse maps. Angular coordinates are identified only by their periods. -/
def AnalyticBand (d : ℝ) : Prop :=
  ∃ a > d, (∀ r s : ℝ, |r| < a → |s| < a → ∀ q p,
    i.tube (r,q) = i.tube (s,p) → r = s ∧ i.toTestFace.map q = i.toTestFace.map p) ∧
    ∀ x ∈ i.tube '' cellBand d, ∃ D : Space → BoxPoint, AnalyticAt ℝ D x ∧
      ∀ᶠ y in 𝓝 x, |(D y).1| < a ∧ i.tube (D y) = y

/-- The actual extension profile, including the normal coordinate and
the fixed compact support, kept for measuring its fractional order. -/
def Profile (s : ℕ) (d : ℝ) (F : ScalarModes →ₗ[ℝ] (Space → Space)) : Prop :=
  0 < d ∧ i.AnalyticBand d ∧ (∀ x y, y ∉ i.tube '' cellBand (d/2) → F x y = 0) ∧
  ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ β 0 = 1 ∧
    Function.support β = ball 0 (d/2) ∧ ∀ x r, |r| ≤ d → ∀ q,
      F x (i.tube (r,q)) = (damped s β x r q).re • i.N q

private def normalPatch (a : ℝ) := {x : Space | ∃ D : Space → BoxPoint,
  AnalyticAt ℝ D x ∧ ∀ᶠ y in 𝓝 x, |(D y).1| < a ∧ i.tube (D y) = y}

private theorem normalPatch_contains {a : ℝ} (pa : 0 < a) :
    range i.toTestFace.map ⊆ interior (i.normalPatch a) := by
  rintro _ ⟨q,rfl⟩
  obtain ⟨D,an,left,right,_⟩ := i.tube_inverse q
  have base : D (i.toTestFace.map q) = (0,q) := by
    simpa [tube,ray] using left.self_of_nhds
  have small : ∀ᶠ y in 𝓝 (i.toTestFace.map q), |(D y).1| < a :=
    an.continuousAt.fst.abs.eventually (gt_mem_nhds (by simpa [base] using pa))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [an.eventually_analyticAt,(small.and right).eventually_nhds] with x hx hm
  exact ⟨D,hx,hm⟩


/-- Extend a normal graph in an arbitrarily thin band, preserving the exact
damped formula on a surrounding strip for the pullback estimates. -/
theorem normal_extension_band {s m : ℕ} (hs : m + 4 ≤ s)
    {K : Set Space} (ck : IsClosed K) (off : Disjoint K (range i.toTestFace.map))
    {ε : ℝ} (pe : 0 < ε) :
    ∃ (D : ScalarModes →ₗ[ℝ] (Space → Space)) (d : ℝ) (β : ℝ → ℝ),
      0 < d ∧ d < ε ∧ i.AnalyticBand d ∧ ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ β 0 = 1 ∧
      Function.support β = ball 0 (d/2) ∧ Disjoint K (i.tube '' cellBand d) ∧
      ContDiff ℝ m (fun p : ScalarModes × Space => D p.1 p.2) ∧
      (∀ x y, y ∉ range i.toTestFace.map → ContDiffAt ℝ ∞ (D x) y) ∧
      (∀ x y, y ∉ i.tube '' cellBand (d/2) → D x y = 0) ∧
      (∀ x q, D x (i.toTestFace.map q) = synthesis s x q • i.N q) ∧
      ∀ x r, |r| ≤ d → ∀ q, D x (i.tube (r,q)) =
        (damped s β x r q).re • i.N q := by
  classical
  obtain ⟨a,pa,sep⟩ := i.tube_separated
  have inc : range i.toTestFace.map ⊆ Kᶜ ∩ interior (i.normalPatch a) :=
    subset_inter (disjoint_left.mp off.symm) (i.normalPatch_contains pa)
  obtain ⟨b,pb,near⟩ := i.small_strip (ck.isOpen_compl.inter isOpen_interior) inc
  let d := min (ε/2) (min (a/2) b)
  have pd : 0 < d := lt_min (half_pos pe) (lt_min (half_pos pa) pb)
  have de : d < ε := (min_le_left _ _).trans_lt (half_lt_self pe)
  have da : d < a := (min_le_right _ _).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self pa))
  have db : d ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  let L := i.tube '' cellBand d
  have cp : IsCompact L := (compact_cellBand d).image (i.tube_analytic i.normal_analytic).continuous
  have sub : L ⊆ Kᶜ ∩ interior (i.normalPatch a) := by
    rintro _ ⟨⟨r,q⟩,⟨hr,_⟩,rfl⟩
    exact near r ((abs_le.mpr hr).trans db) q

  obtain ⟨β,cβ,kβ,zβ,sβ,_⟩ := collar_profile (half_pos pd)
  have hs' : 4 ≤ s := by omega
  let T := fun (t : ScalarModes) (p : BoxPoint) =>
    dampedValue hs' kβ zβ p.1 p.2 t • i.N p.2
  have cT : ContDiff ℝ m (Function.uncurry T) :=
    (Complex.reCLM.contDiff.comp (damped_joint cβ kβ hs)).smul
      (i.normal_analytic.contDiff.comp contDiff_snd.snd)
  let Has := fun x => ∃ p : BoxPoint, |p.1| < a ∧ i.tube p = x
  let F := fun (t : ScalarModes) (x : Space) => if h : Has x then T t h.choose else 0
  have ev (t : ScalarModes) (p : BoxPoint) (hp : |p.1| < a) : F t (i.tube p) = T t p := by
    have h : Has (i.tube p) := ⟨p,hp,rfl⟩
    rw [show F t (i.tube p) = T t h.choose by simp [F,h]]
    obtain ⟨hr,hq⟩ := sep _ _ h.choose_spec.1 hp h.choose.2 p.2 h.choose_spec.2

    have same (r : ℝ) {v w : Plane} (eq : i.toTestFace.map v = i.toTestFace.map w) :
        T t (r,v) = T t (r,w) := by
      obtain ⟨l,n,rfl⟩ := i.emb.injective v w eq
      have pp := damped_periodic s t β r
      refine (periodic_add_int (f := fun q => T t (r,q)) ?_ ?_ v l n).symm
      · rintro ⟨u,w⟩
        simp [T,dampedValue,pp.first,i.normalA]
      · rintro ⟨u,w⟩
        simp [T,dampedValue,pp.second,i.normalB]
    exact (congrArg (fun r => T t (r,h.choose.2)) hr).trans (same _ hq)
  have fixed (t x) (hx : x ∉ i.tube '' cellBand (d/2)) : F t x = 0 := by
    by_cases h : Has x
    · obtain ⟨⟨r,q⟩,hr,rfl⟩ := h
      have z : d/2 ≤ |r| := by
        by_contra! lt
        obtain ⟨p,hp,hq⟩ := i.tube_cell r q
        exact hx ⟨(r,p),⟨abs_le.mp lt.le,hp⟩,hq⟩
      rw [ev t _ hr]
      simp [T,dampedValue,damped_vanish s t (half_pos pd) kβ sβ.subset z]
    simp [F,h]
  have smooth : ContDiff ℝ m (Function.uncurry F) := by
    apply contDiff_iff_contDiffAt.mpr
    rintro ⟨t,x⟩
    by_cases hx : x ∈ L
    · obtain ⟨D,an,localD⟩ := (show x ∈ i.normalPatch a from interior_subset (sub hx).2)
      have cd : ContDiffAt ℝ m (fun p : ScalarModes × Space => D p.2) (t,x) :=
        an.contDiffAt.comp _ contDiffAt_snd
      have ct : ContDiffAt ℝ m (fun p : ScalarModes × Space => T p.1 (D p.2)) (t,x) :=
        cT.contDiffAt.comp _ (contDiffAt_fst.prodMk cd)
      apply ct.congr_of_eventuallyEq
      filter_upwards [continuousAt_snd.eventually localD] with p hp
      change F p.1 p.2 = T p.1 (D p.2)
      exact (congrArg (F p.1) hp.2.symm).trans (ev p.1 _ hp.1)
    · apply (show ContDiffAt ℝ m (fun _ => (0:Space)) (t,x) from contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [continuousAt_snd.eventually (cp.isClosed.isOpen_compl.mem_nhds hx)]
        with p hp
      apply fixed
      rintro ⟨w,hw,e⟩
      exact hp ⟨w,⟨abs_le.mp ((abs_le.mpr hw.1).trans (half_le_self pd.le)),hw.2⟩,e⟩
  have away (t : ScalarModes) (x : Space) (hx : x ∉ range i.toTestFace.map) :
      ContDiffAt ℝ ∞ (F t) x := by
    by_cases m : x ∈ L
    · obtain ⟨P,an,patch⟩ := (show x ∈ i.normalPatch a from interior_subset (sub m).2)
      have ne : (P x).1 ≠ 0 := by
        intro z
        apply hx
        exact ⟨(P x).2,by simpa [tube,ray,z] using patch.self_of_nhds.2⟩
      let α := realCoeff (amplitude s t)
      obtain ⟨n,eq⟩ := (damped_truncated kβ α ne).exists
      have cs : ContDiff ℝ ∞ (fun p : BoxPoint =>
          (collar (square n) α β p.1 p.2).re • i.N p.2) :=
        (Complex.reCLM.contDiff.comp (collar_smooth _ _ cβ)).smul
          (i.normal_analytic.contDiff.comp contDiff_snd)
      apply (cs.contDiffAt.comp x an.contDiffAt).congr_of_eventuallyEq
      filter_upwards [patch,an.continuousAt.fst.eventually eq] with y hy ey
      rw [show F t y = T t (P y) from
        (congrArg (F t) hy.2.symm).trans (ev t _ hy.1)]
      exact congrArg (fun w : ℂ => w.re • i.N (P y).2) (congrFun ey (P y).2)
    apply (show ContDiffAt ℝ ∞ (fun _ => (0:Space)) x from contDiffAt_const).congr_of_eventuallyEq
    filter_upwards [cp.isClosed.isOpen_compl.mem_nhds m] with y hy
    apply fixed
    rintro ⟨w,hw,e⟩
    exact hy ⟨w,⟨abs_le.mp ((abs_le.mpr hw.1).trans (half_le_self pd.le)),hw.2⟩,e⟩
  let D : ScalarModes →ₗ[ℝ] (Space → Space) :=
    { toFun := F
      map_add' := by
        intro t u
        funext x
        by_cases hx : Has x <;> simp [F,T,hx,add_smul]
      map_smul' := by
        intro c t
        funext x
        by_cases hx : Has x <;> simp [F,T,hx,mul_smul] }

  refine ⟨D,d,β,pd,de,⟨a,da,sep,fun _ hy => interior_subset (sub hy).2⟩,cβ,kβ,zβ,sβ,disjoint_left.mpr (fun _ hk hl => (sub hl).1 hk),
    smooth,away,fixed,?_,fun x r hr q => ev x _ (hr.trans_lt da)⟩
  intro x q
  simpa [tube,ray,T,D,dampedValue,damped_zero _ zβ] using
    ev x (0,q) (by simpa using pa)

end CurvedFace
end PlasmaLean.Circular.Construction.Flow.Persist

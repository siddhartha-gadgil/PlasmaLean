/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditNormalBand
public import PlasmaLean.Design.CircularMovingSmoothLiftPair

/-! # Translation energy for the normal graph extension -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Filter Topology MeasureTheory Real Metric
open CoilControl CoilControl.Newton
open scoped ContDiff fwdDiff


open Frequency CurvedFace


/-- A single linear extension, supported in any prescribed thin collar, with
the endpoint estimate for every compatible family of angular translations. -/
theorem CurvedFace.normal_band_square (i : CurvedFace) {n m : ℕ} (pm : 1 ≤ m)
    (hs : m + 4 ≤ n+1)
    {K : Set Space} (ck : IsClosed K) (off : Disjoint K (range i.toTestFace.map))
    {ε : ℝ} (pe : 0 < ε) :
    ∃ (D : ScalarModes →ₗ[ℝ] (Space → Space)) (d : ℝ),
      0 < d ∧ d < ε ∧ i.Profile (n+1) d D ∧ Disjoint K (i.tube '' cellBand d) ∧
      ContDiff ℝ m (fun p : ScalarModes × Space => D p.1 p.2) ∧
      (∀ x y, y ∉ range i.toTestFace.map → ContDiffAt ℝ ∞ (D x) y) ∧
      (∀ x y, y ∉ i.tube '' cellBand (d/2) → D x y = 0) ∧
      (∀ x q, D x (i.toTestFace.map q) = synthesis (n+1) x q • i.N q) ∧
      ∀ (e : Plane), (∀ k, |angularRate k e| ≤ R k 0) →
      ∀ P : AmbientShift, (∀ t r, |r| ≤ d → ∀ q, P.move t (i.tube (r,q)) = i.tube (r,q+t • e)) →
      ∀ x, Summable (fun j : ℕ => ((2:ℝ)^j)^(2*n+1) *
        motionEnergy (shiftedMotion P (D x) (n+1) j)) := by
  obtain ⟨δ,pδ,bd⟩ := i.translated_motion
  obtain ⟨D,d,β,pd,hd,ab,cb,kb,zβ,sβ,dis,cd,away,zero,trace,band⟩ :=
    i.normal_extension_band hs ck off (lt_min pe pδ)
  refine ⟨D,d,pd,(lt_min_iff.mp hd).1,⟨pd,ab,zero,β,cb,kb,zβ,sβ,band⟩,dis,cd,away,zero,trace,?_⟩
  intro e he P sh x
  have cu : ContDiff ℝ 1 (D x) :=
    (cd.of_le (by exact_mod_cast pm : (1 : WithTop ℕ∞) ≤ m)).comp
      (contDiff_const.prodMk contDiff_id)
  exact bd d pd (lt_min_iff.mp hd).2 cb kb (by omega) x e he _
    i.normal_analytic.contDiff _ cu (zero x) (band x) P sh

namespace CurvedFace

/-- Two extensions on disjoint analytic collars. -/
def Profiles (i o : CurvedFace) (s : ℕ) (L : Set Space)
    (D : SurfacePair →ₗ[ℝ] (Space → Space)) : Prop :=
  ∃ F G a b, i.Profile s a F ∧ o.Profile s b G ∧
    i.tube '' cellBand a ⊆ L ∧ o.tube '' cellBand b ⊆ L ∧
    Disjoint (i.tube '' cellBand a) (o.tube '' cellBand b) ∧
    ∀ x, D x = F x.1 + G x.2

/-- Fix the two disjoint graph lifts before choosing velocities. Each pair of
allowed velocities admits a common shift whose own support remains in the same
compact set, and whose shifted displacement satisfies the endpoint estimate. -/
theorem normal_pair_square (i o : CurvedFace) {n m : ℕ} (pm : 1 ≤ m)
    (hs : m + 4 ≤ n+1)
    {A : Set Space} (ca : IsClosed A)
    (ai : Disjoint A (range i.toTestFace.map)) (ao : Disjoint A (range o.toTestFace.map))
    (sep : Disjoint (range i.toTestFace.map) (range o.toTestFace.map)) :
    ∃ (D : SurfacePair →ₗ[ℝ] (Space → Space)) (L : Set Space),
      IsCompact L ∧ Disjoint A L ∧ Profiles i o (n+1) L D ∧
      ContDiff ℝ m (fun p : SurfacePair × Space => D p.1 p.2) ∧
      (∀ x y, y ∉ L → D x y = 0) ∧
      (∀ x q, (i.toTestFace.map q + D x (i.toTestFace.map q) = i.normalChart (synthesis (n+1) x.1) q) ∧
        (o.toTestFace.map q + D x (o.toTestFace.map q) = o.normalChart (synthesis (n+1) x.2) q)) ∧
      (∀ x y, Disjoint (tsupport (D (x,0))) (tsupport (D (0,y)))) ∧
      (∀ x y, y ∉ range i.toTestFace.map ∪ range o.toTestFace.map → ContDiffAt ℝ ∞ (D x) y) ∧
      ∀ e f : Plane, (∀ k, |angularRate k e| ≤ R k 0) → (∀ k, |angularRate k f| ≤ R k 0) →
      ∃ P : AmbientShift, P.Translates i e ∧ P.Translates o f ∧
        (∀ t y, y ∉ L → P.move t y = y) ∧
        ∀ x, Summable (fun j : ℕ => ((2:ℝ)^j)^(2*n+1) *
          motionEnergy (shiftedMotion P (D x) (n+1) j)) := by
  obtain ⟨d,g,pd,pg,ad,ag,dis,shift⟩ := i.uniform_shift_pair o ca ai ao sep
  obtain ⟨F,a,pa,ha,fa,_,cf,af,zf,fi,sf⟩ := i.normal_band_square pm hs ca ai (half_pos pd)
  obtain ⟨G,b,pb,hb,fb,_,cg,ag₁,zg,go,sg⟩ := o.normal_band_square pm hs ca ao (half_pos pg)
  let L := i.tube '' cellBand d
  let M := o.tube '' cellBand g
  have cl : IsCompact L := (compact_cellBand d).image (i.tube_analytic i.normal_analytic).continuous
  have cm : IsCompact M := (compact_cellBand g).image (o.tube_analytic o.normal_analytic).continuous
  have incl : i.tube '' cellBand (a/2) ⊆ L :=
    i.tube_band_mono ((half_le_self pa.le).trans (ha.le.trans (half_le_self pd.le)))
  have incm : o.tube '' cellBand (b/2) ⊆ M :=
    o.tube_band_mono ((half_le_self pb.le).trans (hb.le.trans (half_le_self pg.le)))
  have fl (x y) (hy : y ∉ L) := zf x y (fun h => hy (incl h))
  have gm (x y) (hy : y ∉ M) := zg x y (fun h => hy (incm h))
  let D : SurfacePair →ₗ[ℝ] (Space → Space) :=
    F.comp (LinearMap.fst _ _ _) + G.comp (LinearMap.snd _ _ _)
  refine ⟨D,L ∪ M,cl.union cm,disjoint_union_right.mpr ⟨ad,ag⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · have l := i.tube_band_mono (ha.le.trans (half_le_self pd.le))
    have r := o.tube_band_mono (hb.le.trans (half_le_self pg.le))
    exact ⟨F,G,a,b,fa,fb,l.trans subset_union_left,r.trans subset_union_right,
      Disjoint.mono l r dis,fun _ => rfl⟩
  · exact (cf.comp ((contDiff_fst.fst).prodMk contDiff_snd)).add
      (cg.comp ((contDiff_fst.snd).prodMk contDiff_snd))
  · intro x y hy
    change F x.1 y + G x.2 y = _
    rw [fl _ _ (fun h => hy (.inl h)),gm _ _ (fun h => hy (.inr h)),add_zero]
  · intro x q
    have hi := disjoint_left.mp dis (i.face_in_band pd (mem_range_self q))
    have ho := disjoint_right.mp dis (o.face_in_band pg (mem_range_self q))
    simp [D,fl _ _ ho,gm _ _ hi,fi,go,normalChart]
  · intro x y
    simp only [D,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.fst_apply,LinearMap.snd_apply,
      map_zero,add_zero,zero_add]
    exact Disjoint.mono (closure_minimal (fun z hz => by
      by_contra h; exact hz (fl x z h)) cl.isClosed)
      (closure_minimal (fun z hz => by by_contra h; exact hz (gm y z h)) cm.isClosed) dis
  · intro x y hy
    exact (af x.1 y (fun m => hy (.inl m))).add (ag₁ x.2 y (fun m => hy (.inr m)))
  intro e f he hf
  obtain ⟨P,on,other,out⟩ := shift e f
  refine ⟨P,?_,?_,out,?_⟩
  · intro t q
    simpa [tube,ray] using on t 0 (by simpa using (half_pos pd).le) q
  · intro t q
    simpa [tube,ray] using other t 0 (by simpa using (half_pos pg).le) q
  have sh t r (hr : |r| ≤ a) := on t r (hr.trans ha.le)
  have sh' t r (hr : |r| ≤ b) := other t r (hr.trans hb.le)
  intro x
  have regF : ContDiff ℝ 1 (F x.1) :=
    (cf.of_le (by exact_mod_cast pm : (1 : WithTop ℕ∞) ≤ m)).comp
      (contDiff_const.prodMk contDiff_id)
  have regG : ContDiff ℝ 1 (G x.2) :=
    (cg.of_le (by exact_mod_cast pm : (1 : WithTop ℕ∞) ≤ m)).comp
      (contDiff_const.prodMk contDiff_id)
  refine ((sf e he P sh x.1).add (sg f hf P sh' x.2)).congr ?_
  intro j
  change _ + _ = _ * motionEnergy (shiftedMotion P (F x.1 + G x.2) _ _)
  rw [shiftedMotion_add,motionEnergy_separated cl cm dis (shiftedMotion_smooth P regF _ _)
    (shiftedMotion_smooth P regG _ _)
    (fun y hy => shiftedMotion_outside i sh (zf x.1) _ _ y (fun h => hy (incl h)))
    (fun y hy => shiftedMotion_outside o sh' (zg x.2) _ _ y (fun h => hy (incm h))),mul_add]

end CurvedFace
end PlasmaLean.Circular.Construction.Flow.Persist

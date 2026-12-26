/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingAngularTranslation

/-! # Simultaneous angular translations and invariance of the three domains -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open Filter Topology Metric
open scoped ContDiff

namespace AmbientShift

variable (P Q : AmbientShift)

/-- An action fixing the complement of a set keeps every orbit from that set inside. -/
theorem stays {L : Set Space} (fix : ∀ t x, x ∉ L → P.move t x = x)
    (t : ℝ) {x : Space} (hx : x ∈ L) : P.move t x ∈ L := by
  by_contra bad
  have h := fix (-t) _ bad
  rw [P.inverse] at h
  exact bad (h ▸ hx)

/-- Two actions on disjoint sets commute for all choices of their times. -/
theorem commute_of_separate {L : Set Space} (fix : ∀ t x, x ∉ L → P.move t x = x)
    (out : ∀ t x, x ∈ L → Q.move t x = x) (t u : ℝ) (x : Space) :
    P.move t (Q.move u x) = Q.move u (P.move t x) := by
  by_cases hx : x ∈ L
  · rw [out u x hx,out u _ (P.stays fix t hx)]
  have hy : Q.move u x ∉ L := by
    intro h
    have m := out (-u) _ h
    rw [Q.inverse] at m
    exact hx (m.symm ▸ h)
  rw [fix t _ hy,fix t x hx]

/-- Simultaneous action when the two one-parameter groups commute. -/
def joint (comm : ∀ t u x, P.move t (Q.move u x) = Q.move u (P.move t x)) :
    AmbientShift where
  move t x := P.move t (Q.move t x)
  smooth := P.smooth.comp (contDiff_fst.prodMk Q.smooth)
  zero x := by rw [Q.zero,P.zero]
  add t u x := by rw [P.add,Q.add,comm u t]
  compact := by
    obtain ⟨L,cL,hL⟩ := P.compact
    obtain ⟨M,cM,hM⟩ := Q.compact
    refine ⟨L ∪ M,cL.union cM,?_⟩
    intro t x hx
    rw [hM t x (fun h => hx (Or.inr h)),hL t x (fun h => hx (Or.inl h))]

/-- Translation in prescribed coordinates of an embedded face. -/
def Translates (i : CurvedFace) (e : Plane) :=
  ∀ t q, P.move t (i.toTestFace.map q) = i.toTestFace.map (q+t • e)

variable {P} {i o : CurvedFace} {e f : Plane}

namespace Translates

/-- A translated point belongs to the face precisely when its initial position does. -/
theorem face (h : P.Translates i e) (t : ℝ) (x : Space) :
    P.move t x ∈ range i.toTestFace.map ↔ x ∈ range i.toTestFace.map := by
  have m (s : ℝ) : MapsTo (P.move s) (range i.toTestFace.map) (range i.toTestFace.map) := by
    rintro _ ⟨q,rfl⟩
    exact ⟨_,(h s q).symm⟩
  exact ⟨fun hx => P.inverse t x ▸ m (-t) hx,fun hx => m t hx⟩

/-- Follow the action from time zero to time t without crossing the face. -/
theorem travel (h : P.Translates i e) (t : ℝ) {x : Space}
    (hx : x ∉ range i.toTestFace.map) :
    JoinedIn (range i.toTestFace.map)ᶜ x (P.move t x) := by
  have c : Continuous (fun s => P.move s x) :=
    P.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have j := ((convex_univ : Convex ℝ (univ : Set ℝ)).isPathConnected
    univ_nonempty |>.joinedIn 0 trivial t trivial).map c.continuousOn
  rw [P.zero] at j
  exact j.mono (image_subset_iff.mpr fun s _ => mt (h.face s x).mp hx)

/-- Membership of the core is invariant even if the reference point moves. -/
theorem core (h : P.Translates i e) (t : ℝ) (x : Space) :
    P.move t x ∈ PhaseData.core i.R i.z ↔ x ∈ PhaseData.core i.R i.z := by
  constructor
  · intro m
    have n : P.move t x ∉ range i.toTestFace.map := pathComponentIn_subset m
    exact JoinedIn.trans m (h.travel t (mt (h.face t x).mpr n)).symm
  · intro m
    exact JoinedIn.trans m (h.travel t (pathComponentIn_subset m))

/-- The exterior including the interface is invariant. -/
theorem exterior (h : P.Translates i e) (t : ℝ) (x : Space) :
    P.move t x ∈ (PhaseData.core i.R i.z)ᶜ ↔ x ∈ (PhaseData.core i.R i.z)ᶜ :=
  not_congr (h.core t x)

/-- The region between the two translated faces is invariant. -/
theorem shell (h : P.Translates i e) (g : P.Translates o f) (t : ℝ) (x : Space) :
    P.move t x ∈ PhaseData.core o.R o.z \ PhaseData.core i.R i.z ↔
      x ∈ PhaseData.core o.R o.z \ PhaseData.core i.R i.z :=
  and_congr (g.core t x) (h.exterior t x)

private theorem invariant_image {D : Set Space} {t : ℝ} (m : ∀ x, P.move t x ∈ D ↔ x ∈ D) :
    P.move t '' D = D := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (m x).mpr hx
  · intro x hx
    obtain ⟨y,rfl⟩ := (P.homeomorph t).surjective x
    exact ⟨y,(m y).mp hx,rfl⟩


/-- The image of the core under the shift is the same core. -/
theorem core_image (h : P.Translates i e) (t : ℝ) :
    P.move t '' PhaseData.core i.R i.z = PhaseData.core i.R i.z :=
  invariant_image (h.core t)

/-- The image of the exterior under the shift is the same exterior. -/
theorem exterior_image (h : P.Translates i e) (t : ℝ) :
    P.move t '' (PhaseData.core i.R i.z)ᶜ = (PhaseData.core i.R i.z)ᶜ :=
  invariant_image (h.exterior t)

/-- The shift maps the shell onto itself. -/
theorem shell_image (h : P.Translates i e) (g : P.Translates o f) (t : ℝ) :
    P.move t '' (PhaseData.core o.R o.z \ PhaseData.core i.R i.z) =
      PhaseData.core o.R o.z \ PhaseData.core i.R i.z :=
  invariant_image (h.shell g t)

end Translates

end AmbientShift

/-- Independent angular velocities on disjoint faces are realized by
a single smooth compactly supported ambient action. -/
theorem CurvedFace.shift_pair (i o : CurvedFace)
    (off : Disjoint (range i.toTestFace.map) (range o.toTestFace.map)) (e f : Plane) :
    ∃ P : AmbientShift, P.Translates i e ∧ P.Translates o f := by
  obtain ⟨P,d,pd,_,dis,fixed,shift⟩ := i.angular_translation_band e
    (show IsClosed (range o.toTestFace.map) from
      o.emb.periodicTorus.isCompact_range_torusMap.isClosed) off.symm one_pos
  have cp := (CurvedFace.compact_cellBand d).image (i.tube_analytic i.normal_analytic).continuous
  obtain ⟨Q,shiftQ,out⟩ := o.angular_translation f cp.isClosed dis.symm
  have on : P.Translates i e := by
    intro t q
    simpa [CurvedFace.tube,CurvedFace.ray] using shift t 0 (by simpa using (half_pos pd).le) q
  have sub : range i.toTestFace.map ⊆ i.tube '' CurvedFace.cellBand d := by
    rintro _ ⟨q,rfl⟩
    obtain ⟨p,hp,hq⟩ := i.tube_cell 0 q
    exact ⟨(0,p),⟨abs_le.mp (by simpa using pd.le),hp⟩,by
      simpa [CurvedFace.tube,CurvedFace.ray] using hq⟩
  let comm := P.commute_of_separate Q fixed out
  refine ⟨P.joint Q comm,?_,?_⟩
  · intro t q
    change P.move t (Q.move t _) = _
    rw [out t _ (sub (mem_range_self q)),on t q]
  · intro t q
    change P.move t (Q.move t _) = _
    rw [comm,fixed t _ (disjoint_left.mp dis (mem_range_self q)),shiftQ]

end PlasmaLean.Circular.Construction.Flow.Persist

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelCollisionFrames

/-! # Global bijection of incoming momentum coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields
open scoped RealInnerProductSpace

namespace Collision

/-- Total lab energy and momentum of any two incident ions are future timelike. -/
theorem pair_timelike (x : Space × Space) :
    ‖x.1+x.2‖ < H D x.1 + H T x.2 :=
  (norm_add_le _ _).trans_lt (add_lt_add (timelike positive.1 _) (timelike positive.2.1 _))

/-- Frame of a pair of incident lab momenta. -/
def labFrame (x : Space × Space) : Frame :=
  Frame.fromLab (x.1+x.2) (H D x.1 + H T x.2) (pair_timelike x)

/-- Frame determined by total momentum and centered deuteron momentum. -/
def centerFrame (x : Space × Space) : Frame :=
  Frame.fromCenter x.1 (H D x.2 + H T (-x.2))
    (add_pos (H_pos positive.1 _) (H_pos positive.2.1 _))

/-- Change variables from the incident laboratory pair to total momentum and
center-frame deuteron momentum. -/
def toCenter (x : Space × Space) : Space × Space :=
  (x.1+x.2,(labFrame x).reverse.momentum (H D x.1) x.1)

/-- Boost the opposite center-frame incident momenta into the laboratory. -/
def toLab (x : Space × Space) : Space × Space :=
  ((centerFrame x).momentum (H D x.2) x.2,(centerFrame x).momentum (H T (-x.2)) (-x.2))

/-- Momentum and energy after boosting the center-frame incident pair. -/
theorem boosted_totals (x : Space × Space) :
    (toLab x).1 + (toLab x).2 = x.1 ∧
    H D (toLab x).1 + H T (toLab x).2 = (centerFrame x).U := by
  have e : (centerFrame x).W-H D x.2 = H T (-x.2) := add_sub_cancel_left _ _
  have q := (centerFrame x).conserve (H D x.2) x.2
  rw [e,(centerFrame x).transform_H positive.1,(centerFrame x).transform_H positive.2.1] at q
  exact q

/-- The transformed data reconstruct the same boost from either set of coordinates. -/
theorem boosted_frame (x : Space × Space) : labFrame (toLab x) = centerFrame x :=
  Frame.eq_of_lab _ _ (boosted_totals x).1 (boosted_totals x).2

/-- Inverse boost of the incident triton is the negative of the centered deuteron
momentum. The two ion energies add to the invariant mass. -/
theorem centered_totals (x : Space × Space) :
    -(toCenter x).2 = (labFrame x).reverse.momentum (H T x.2) x.2 ∧
    H D (toCenter x).2 + H T (-(toCenter x).2) = (labFrame x).W := by
  have q := (labFrame x).to_center (v := x.1) (w := x.2) (h := H D x.1) (k := H T x.2)
    rfl rfl
  rw [(labFrame x).reverse.transform_H positive.1,
    (labFrame x).reverse.transform_H positive.2.1] at q
  have e : -(toCenter x).2 = (labFrame x).reverse.momentum (H T x.2) x.2 :=
    neg_eq_of_add_eq_zero_right q.1
  exact ⟨e,by rw [e]; exact q.2⟩

/-- Agreement of the frames reconstructed from the two center variables. -/
theorem centered_frame (x : Space × Space) : centerFrame (toCenter x) = labFrame x :=
  Frame.eq_of_center _ _ rfl (centered_totals x).2

/-- Global inverse in the direction starting with total and center momenta. -/
theorem toCenter_toLab (x : Space × Space) : toCenter (toLab x) = x := by
  apply Prod.ext (boosted_totals x).1
  change (labFrame (toLab x)).reverse.momentum (H D (toLab x).1) (toLab x).1 = _
  rw [boosted_frame]
  have z := ((centerFrame x).inverse (H D x.2) x.2).1
  rw [(centerFrame x).transform_H positive.1] at z
  exact z

/-- Global inverse in the direction starting with an arbitrary incident pair. -/
theorem toLab_toCenter (x : Space × Space) : toLab (toCenter x) = x := by
  rw [toLab,centered_frame,(centered_totals x).1]
  have a := ((labFrame x).back (H D x.1) x.1).1
  have b := ((labFrame x).back (H T x.2) x.2).1
  rw [(labFrame x).reverse.transform_H positive.1] at a
  rw [(labFrame x).reverse.transform_H positive.2.1] at b
  exact Prod.ext a b

/-- No launch cutoff is needed for the inverse-coordinate identities. -/
def incomingEquiv : (Space × Space) ≃ (Space × Space) :=
  ⟨toCenter,toLab,toLab_toCenter,toCenter_toLab⟩

/-- Applying the full change of variables to the accepted incident data
recovers exactly the frame used for the outgoing momenta. -/
theorem Incident.coordinates (i : Incident) : centerFrame (toCenter (i.pD,i.pT)) = i.frame := by
  rw [centered_frame]
  exact Frame.eq_of_lab _ _ rfl i.lab_eq.symm

end Collision

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallShellEndpoints

/-! # Positive normal height of an exterior point -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist






open Filter Topology


theorem CurvedFace.height_positive (i : CurvedFace) {D : Set Space} (o : i.Outward D)
    {d : ℝ} (pd : 0 < d) :
    ∃ h : ℝ, 0 < h ∧ ∀ x : BoxPoint, |x.1| < h → i.tube x ∉ closure D → x.1 ∈ Ioo 0 d := by
  obtain ⟨a,pa,side⟩ := o
  refine ⟨min a d,lt_min pa pd,?_⟩
  rintro ⟨r,q⟩ hr off
  change |r| < min a d at hr
  obtain ⟨ha,hd⟩ := lt_min_iff.mp hr
  refine ⟨?_,(abs_lt.mp hd).2⟩
  rcases lt_trichotomy r 0 with neg|rfl|pos
  · have m := (side (-r) ⟨neg_pos.mpr neg,by rwa [abs_of_neg neg] at ha⟩ q).1
    rw [neg_neg] at m
    exact (off (subset_closure m)).elim
  · let f := fun t : ℝ => i.tube (-t,q)
    have c : Continuous f := (i.tube_analytic i.normal_analytic).continuous.comp
      (continuous_id.neg.prodMk continuous_const)
    have s : MapsTo f (Ioo 0 a) D := fun t ht => (side t ht q).1
    have z : (0:ℝ) ∈ closure (Ioo 0 a) := by
      rw [closure_Ioo pa.ne]
      exact left_mem_Icc.mpr pa.le
    exact (off (by simpa [f] using s.closure c z)).elim
  · exact pos

end Persist

end PlasmaLean.Circular.Construction.Flow

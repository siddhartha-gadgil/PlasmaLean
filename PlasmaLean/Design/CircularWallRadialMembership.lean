/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallHeightUnique
public import PlasmaLean.Design.CircularWallAway

/-! # Region membership along a normal segment -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
namespace CurvedFace

variable {i : CurvedFace} {R z : ℝ → ℝ → ℝ} {d : ℝ} {v : Label} {Φ : Space ≃ₜ Space}

def strip (i : CurvedFace) (d : ℝ) := i.tube '' (Ioo (-d) d ×ˢ univ)

theorem end_off (sep : i.UniqueBand d) {r : ℝ} (e : |r| = d) (q : Plane) :
    i.tube (r,q) ∉ i.strip d := by
  rintro ⟨⟨s,p⟩,⟨hs,_⟩,eq⟩
  have lt : |s| < d := abs_lt.mpr hs
  have same := (sep s r lt.le e.le p q eq).1
  exact lt.ne (by rwa [same])

theorem radial_transfer (sep : i.UniqueBand d) (des : i.Descends v)
    (small : ∀ q, |v q| < d)
    (boundary : Φ '' range (torusMap R z) = range (fun q => i.tube (v q,q)))
    (q : Plane) {r t : ℝ} (hr : |r| ≤ d) (ht : |t| ≤ d)
    (off : v q ∉ uIcc r t) :
    i.tube (r,q) ∈ Φ '' core R z ↔ i.tube (t,q) ∈ Φ '' core R z := by
  let f := fun s : ℝ => i.tube (s,q)
  have cf : Continuous f :=
    (i.tube_analytic i.normal_analytic).continuous.comp (continuous_id.prodMk continuous_const)
  have path := ((convex_Icc (min r t) (max r t)).isPathConnected
    ⟨r,left_mem_uIcc⟩).image cf
  refine core_segment Φ path ?_ (mem_image_of_mem f left_mem_uIcc)
    (mem_image_of_mem f right_mem_uIcc)
  rw [boundary]
  apply disjoint_left.mpr
  rintro _ ⟨s,hs,rfl⟩ ⟨p,hp⟩
  have sp : |s| ≤ d := abs_le.mpr ⟨(le_min (abs_le.mp hr).1 (abs_le.mp ht).1).trans hs.1,
    hs.2.trans (max_le (abs_le.mp hr).2 (abs_le.mp ht).2)⟩
  obtain ⟨e,h⟩ := sep (v p) s (small p).le sp p q hp
  apply off
  rwa [← des p q h,e]

theorem radial_membership (pd : 0 < d) (sep : i.UniqueBand d) (des : i.Descends v)
    (small : ∀ q, |v q| < d)
    (boundary : Φ '' range (torusMap R z) = range (fun q => i.tube (v q,q)))
    (away : ∀ y ∉ i.strip d, y ∈ Φ '' core R z ↔ y ∈ core R z)
    (q : Plane) (inside : i.tube (-d,q) ∈ core R z) (outside : i.tube (d,q) ∉ core R z)
    {r : ℝ} (hr : |r| < d) (ne : r ≠ v q) :
    i.tube (r,q) ∈ Φ '' core R z ↔ r < v q := by
  have f {t : ℝ} := radial_transfer (t := t) sep des small boundary q hr.le
  have a : |d| = d := abs_of_pos pd
  have b : |-d| = d := by rw [abs_neg,a]
  obtain ⟨l,u⟩ := abs_lt.mp (small q)
  rcases ne.lt_or_gt with h|h
  · rw [f b.le (fun m => (max_lt h l).not_ge m.2),away _ (end_off sep b q)]
    exact iff_of_true inside h
  · rw [f a.le (fun m => (lt_min h u).not_ge m.1),away _ (end_off sep a q)]
    exact iff_of_false outside h.not_gt

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow

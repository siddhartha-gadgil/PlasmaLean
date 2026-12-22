/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallRadialMembership
public import PlasmaLean.Design.CircularWallExceptional

/-! # Actual gain and loss regions of a moved core -/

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
variable {i : CurvedFace} {d : ℝ} {u v : Label}

theorem layer_sub (a : ∀ q, |u q| < d) (b : ∀ q, |v q| < d) :
    i.tube '' layer u v ⊆ i.strip d := by
  apply image_mono
  exact fun p hp => ⟨⟨(abs_lt.mp (a _)).1.trans hp.2.1,
    hp.2.2.trans_lt (abs_lt.mp (b _)).2⟩,trivial⟩

theorem layer_iff (sep : i.UniqueBand d) (du : i.Descends u) (dv : i.Descends v)
    (a : ∀ q, |u q| < d) (b : ∀ q, |v q| < d)
    {r : ℝ} (hr : |r| < d) {q : Plane} (hq : q ∈ angularOpen) :
    i.tube (r,q) ∈ i.tube '' layer u v ↔ u q < r ∧ r ≤ v q := by
  refine ⟨?_,fun h => ⟨(r,q),⟨hq,h⟩,rfl⟩⟩
  rintro ⟨⟨s,p⟩,⟨_,hs⟩,e⟩
  have lt : |s| < d := abs_lt.mpr ⟨(abs_lt.mp (a p)).1.trans hs.1,
    hs.2.trans_lt (abs_lt.mp (b p)).2⟩
  obtain ⟨eq,h⟩ := sep s r lt.le hr.le p q e
  rw [← eq,← du p q h,← dv p q h]
  exact hs

def Changes (i : CurvedFace) (v : Label) (D E : Set Space) :=
  (E \ D =ᵐ[volume] i.tube '' layer (fun _ => 0) v) ∧
  (D \ E =ᵐ[volume] i.tube '' layer v (fun _ => 0))

theorem changed {R z : ℝ → ℝ → ℝ} (emb : EmbeddedTorus R z)
    (ran : range i.toTestFace.map = range (torusMap R z))
    (out : i.Outward (core R z)) :
    ∃ d ε : ℝ, 0 < d ∧ 0 < ε ∧ ∀ (Φ : Space ≃ₜ Space) (v : Label),
      (∀ x, dist (Φ x) x < ε) → ContDiff ℝ 1 v → i.Descends v → (∀ q, |v q| < d) →
      Φ '' range (torusMap R z) = range (fun q => i.tube (v q,q)) →
      i.Changes v (core R z) (Φ '' core R z) := by
  obtain ⟨a,pa,uniq⟩ := i.unique_band
  obtain ⟨b,pb,side⟩ := out
  let d := min a (b/2)
  have pd : 0 < d := lt_min pa (half_pos pb)
  have db : d < b := (min_le_right _ _).trans_lt (half_lt_self pb)
  have sep : i.UniqueBand d := fun r s hr hs =>
    uniq r s (hr.trans (min_le_left _ _)) (hs.trans (min_le_left _ _))
  have near : ∀ x ∈ range (torusMap R z), i.strip d ∈ 𝓝 x := by
    rw [← ran]
    rintro _ ⟨q,rfl⟩
    exact i.tube_neighbourhood pd q
  obtain ⟨ε,pe,away⟩ := away_core emb near
  refine ⟨d,ε,pd,pe,?_⟩
  intro Φ v close cv des small boundary
  have dz : i.Descends (fun _ => 0) := fun _ _ _ => rfl
  have sz : ∀ _ : Plane, |(0:ℝ)| < d := fun _ => by simpa using pd
  unfold Changes
  apply eventually_and.mp
  filter_upwards [i.exceptional pd cv] with y exc
  simp only [Set.mem_sdiff]
  by_cases hy : y ∈ i.strip d
  · obtain ⟨q,hq,r,hr,rfl⟩ := exc.2.2 hy
    have nr : r ≠ 0 := by
      rintro rfl
      exact exc.1 ⟨q,by simp [tube,ray]⟩
    have nv : r ≠ v q := fun e => exc.2.1 ⟨q,by rw [e]⟩
    have lt : |r| < d := abs_lt.mpr hr
    obtain ⟨inner,outer⟩ := side d ⟨pd,db⟩ q
    have before : i.tube (r,q) ∈ core R z ↔ r < 0 := by
      rcases nr.lt_or_gt with l|l
      · have m := (side (-r) ⟨neg_pos.mpr l,by linarith [hr.1]⟩ q).1
        rw [neg_neg] at m
        exact iff_of_true m l
      · exact iff_of_false (fun h => (side r ⟨l,hr.2.trans db⟩ q).2 (subset_closure h)) l.not_gt
    rw [before,radial_membership pd sep des small boundary (away Φ close) q inner
      (fun h => outer (subset_closure h)) lt nv,layer_iff sep dz des sz small lt hq,
      layer_iff sep des dz small sz lt hq]
    simp only [not_lt,le_iff_lt_or_eq, nr, nr.symm, nv, nv.symm, or_false]
    exact ⟨and_comm,and_comm⟩
  · have a : y ∉ i.tube '' layer (fun _ => 0) v := fun h => hy (layer_sub sz small h)
    have b : y ∉ i.tube '' layer v (fun _ => 0) := fun h => hy (layer_sub small sz h)
    simp [a,b,away Φ close y hy]

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow

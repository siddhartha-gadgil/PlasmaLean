/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutProfile

/-! # Finite-resolution kinetic profiles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts



open Burn.Operating Bath.Burn Bath.Burn.Retain

variable {T : ℝ} {hT : T ∈ Icc 15 15.01} {a : Retain.Layer T hT 0.01}
    {b : Retain.Layer T hT 0.009} {h : PulseHistory 10}
    {A O E B bad : Set Space} {M L : ℝ} {U : ℝ → Set Space}
    {m : ℝ → PulseSpecies → Moment}

structure ProfileData (a : Retain.Layer T hT 0.01) (b : Retain.Layer T hT 0.009)
    (M : ℝ) (A O E bad : Set Space) (m : ℝ → PulseSpecies → Moment) : Prop where
  measurable : MeasurableSet bad
  bound : ∀ t ∈ Retain.I, ∀ i, MomentBound (m t i) E M
  first : ∀ t ∈ Retain.I, ∀ i, Matched (m t i) (a.count i t) (a.temp i t) (A \ bad)
  second : ∀ t ∈ Retain.I, ∀ i, Matched (m t i) (0.9*b.count i t) (b.temp i t)
    ((O \ A) \ bad)

structure ProfileReadout (h : PulseHistory 10) (U : ℝ → Set Space) (L : ℝ)
    (m : ℝ → PulseSpecies → Moment) : Prop where
  density : ∀ r ∈ Icc (0:ℝ) 1, ∀ t ∈ Retain.I, ∀ i,
    ((h.volume r).species i).density t = (m t i).density (annulus U L r)
  temperature : ∀ r ∈ Icc (0:ℝ) 1, ∀ t ∈ Retain.I, ∀ i,
    ((h.volume r).species i).temperature t = (m t i).temperature (annulus U L r)

structure ProfileMargins (g : Geometry) (a : Retain.Layer T hT 0.01) (b : Retain.Layer T hT 0.009)
    (h : PulseHistory 10) : Prop where
  density : ∀ r ∈ Icc (0:ℝ) (g.θ/2), ∀ t ∈ Retain.I, ∀ i, (Retain.species g a b r i).density t -
    5*10^18 ≤ ((h.volume r).species i).density t
  core : ∀ r ∈ Icc (0:ℝ) (g.θ/2), ∀ t ∈ Retain.I, ∀ i, (Retain.species g a b r i).temperature t -
    0.25 ≤ ((h.volume r).species i).temperature t
  edge : ∀ t ∈ Retain.I, ∀ i, ((h.volume 1).species i).temperature t ≤
    (Retain.species g a b 1 i).temperature t + 3.5

private theorem reference {q t : ℝ} (a : Retain.Layer T hT q) (ht : t ∈ Retain.I) (i : PulseSpecies) :
    a.count i t ∈ Icc 0.4 1 ∧ a.temp i t ∈ Icc 0 20 := by
  have z := a.temperature_margin ht i
  refine ⟨?_,⟨by linarith [z.1],by linarith [z.2]⟩⟩
  have ash := (a.cell.bounds t ht).ash
  unfold Retain.Stock.ash at ash
  have fast := (a.cell.bounds t ht).fast.1
  cases i <;> norm_num [Retain.Layer.count,Retain.Stock.fuel] <;>
    constructor <;> linarith [(a.cell.bounds t ht).burn]


theorem profile_margins (n : Nested A O E B U) (hl : 1 ≤ L)
    (pm : 20 ≤ M) (data : ProfileData a b M A O E bad m) (read : ProfileReadout h U L m)
    (core : ∀ r ∈ Icc (0:ℝ) (n.geometry.θ/2), annulus U L r ⊆ A)
    (edge : annulus U L 1 ⊆ E \ A)
    (small : ∀ r ∈ Icc (0:ℝ) 1,
      2*M*volume.real (annulus U L r ∩ (bad ∪ Oᶜ)) ≤ 0.001*volume.real (annulus U L r)) :
    ProfileMargins n.geometry a b h := by
  have po := n.inner.trans n.middle
  have mo := (n.reg _ (show volume.real O / volume.real E ∈ Icc (0:ℝ) 1 from
    ⟨(div_pos po n.geometry.pos).le,((div_lt_one n.geometry.pos).mpr n.outer).le⟩)).op.measurableSet
  rw [n.second] at mo
  have w := data.measurable.union mo.compl
  have d : 0 < resolution L := Real.rpow_pos_of_pos (zero_lt_one.trans_le hl) _
  have aux (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      MeasurableSet (annulus U L r) ∧ Bornology.IsBounded (annulus U L r) ∧
      annulus U L r ⊆ E ∧ 0 < volume.real (annulus U L r) := by
    have x : min 1 (r+resolution L) ∈ Icc (0:ℝ) 1 :=
      ⟨le_min zero_le_one (by linarith [hr.1]),min_le_left _ _⟩
    have y : max 0 (r-resolution L) ∈ Icc (0:ℝ) 1 :=
      ⟨le_max_left _ _,max_le zero_le_one (by linarith [hr.2])⟩
    exact ⟨(n.reg _ x).op.measurableSet.diff (n.reg _ y).op.measurableSet,
      (n.reg _ x).bd.subset sdiff_subset,sdiff_subset.trans
        ((n.mono x (by simp : (1:ℝ) ∈ Icc 0 1) x.2).trans n.last.subset),
      (mul_pos d n.geometry.pos).trans_le (annulus_volume n hl hr)⟩
  have ineq (r) (hr : r ∈ Icc (0:ℝ) (n.geometry.θ/2)) (t) (ht : t ∈ Retain.I) (i) :
      (Retain.species n.geometry a b r i).density t - 5*10^18 ≤ ((h.volume r).species i).density t ∧
      (Retain.species n.geometry a b r i).temperature t - 0.25 ≤
        ((h.volume r).species i).temperature t := by
    have x : r ≤ n.geometry.θ := by linarith [hr.2,n.geometry.inner]
    have y : r ∈ Icc (0:ℝ) 1 := ⟨hr.1,x.trans n.geometry.outer.le⟩
    obtain ⟨md,bd,s,p⟩ := aux r y
    obtain ⟨pn,pt⟩ := reference a ht i
    have z := moment_error md bd s p (data.bound _ ht i) w pm
      ⟨show 0.3 ≤ a.count i t by linarith [pn.1],pn.2⟩ pt
      ((data.first t ht i).filter_mono (ae_mono (Measure.restrict_mono
        (sdiff_subset_sdiff (core _ hr) subset_union_left) le_rfl))) (small r y)
    rw [read.density r y t ht,read.temperature r y t ht]
    simpa only [Retain.species,ite_eq_left x] using And.intro z.1 z.2.1
  refine ⟨fun r hr t ht i => (ineq r hr t ht i).1,fun r hr t ht i => (ineq r hr t ht i).2,?_⟩
  intro t ht i
  obtain ⟨md,bd,s,p⟩ := aux 1 (by simp)
  obtain ⟨pn,pt⟩ := reference b ht i
  have sub : annulus U L 1 \ (bad ∪ Oᶜ) ⊆ (O \ A) \ bad := by grind
  have z := moment_error md bd s p (data.bound _ ht i) w pm
    (show 0.9*b.count i t ∈ Icc (0.3:ℝ) 1 by constructor <;> linarith [pn.1,pn.2]) pt
    ((data.second t ht i).filter_mono (ae_mono (Measure.restrict_mono sub le_rfl))) (small _ (by simp))
  rw [read.temperature 1 (by simp) t ht]
  simp only [Retain.species,ite_eq_right (not_le.mpr n.geometry.outer)]
  linarith [z.2.2]

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

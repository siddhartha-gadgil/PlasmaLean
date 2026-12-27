/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import TauCeti.Topology.Order.Interval.Basic
public import PlasmaLean.Design.CircularMovingGraphRelCapStopPulse

/-! # Stopping smoothed pulses on a common field history -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


variable {q m : Fin 6 → ℝ} {S T ρ M N P R δ : ℝ}
    {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}

/-- First contact with a fixed momentum budget or strict survival up to
the prescribed final time. The observable is measured on the prefix itself. -/
structure FirstStop (T L P : ℝ) (q : Fin 6 → ℝ) (k : MaxwellGroup.Kernel)
    {S : ℝ} (ps : 0 ≤ S) (u : History S) : Prop where
  length : S ≤ T
  before : ∀ t ∈ Ico 0 S, envelope P q k ps u t < L
  endpoint : envelope P q k ps u S = L ∨ (S = T ∧ envelope P q k ps u S < L)

theorem FirstStop.bound {L : ℝ} (w : FirstStop S L P q k p u) :
    ∀ t ∈ Icc 0 T, envelope P q k p u t ≤ L := by
  rintro t ⟨ht,h⟩
  rcases h.eq_or_lt with rfl|h
  · exact w.endpoint.elim Eq.le (fun e => e.2.le)
  exact (w.before t ⟨ht,h⟩).le

theorem Pulse.stop_support (r : Pulse a h m pm k p D δ R x₀ u₀ u f) {L : ℝ}
    (w : FirstStop S L P q k p u) :
    ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f t z = 0 := by
  intro t ht
  filter_upwards [(r.location t ht).2] with z hz h
  exact hz (fun e => h (closedBall_subset_closedBall (w.bound t ht) e))

theorem envelope_cont : Continuous (envelope P q k p u) :=
  continuous_const.add (intervalIntegral.continuous_primitive
    (fun _ _ => (electricRate_cont q k p u).intervalIntegrable _ _) 0)

theorem first_stop (pt : 0 < T) (k : MaxwellGroup.Kernel) (u : History T)
    (q : Fin 6 → ℝ) {L : ℝ} (lp : P < L) :
    ∃ S : ℝ, ∃ ps : 0 < S, ∃ le : S ≤ T, FirstStop T L P q k ps.le (prefixHistory le u) := by
  let w := envelope P q k pt.le u
  have h₀ : w 0 ∈ Iio L := by simpa [w,envelope] using lp
  by_cases h : ∃ t ∈ Icc 0 T, w t ∉ Iio L
  · obtain ⟨s,hs,ps,n,b,lt⟩ := isOpen_Iio.exists_first_exit
      (γ:=w) envelope_cont.continuousOn h₀ h
    rw [closure_Iio] at b
    refine ⟨s,ps,hs.2,hs.2,fun t ht => ?_,Or.inl ?_⟩
    · rw [prefix_envelope (p:=pt.le) hs.2 u (Ico_subset_Icc_self ht)]
      exact lt t ht
    rw [prefix_envelope (p:=pt.le) hs.2 u ⟨ps.le,le_rfl⟩]
    exact le_antisymm b (le_of_not_gt n)
  push Not at h
  refine ⟨T,pt,le_rfl,le_rfl,fun t ht => ?_,Or.inr ⟨rfl,?_⟩⟩
  · rw [prefix_envelope (p:=pt.le) le_rfl u (Ico_subset_Icc_self ht)]
    exact h t (Ico_subset_Icc_self ht)
  rw [prefix_envelope (p:=pt.le) le_rfl u ⟨pt.le,le_rfl⟩]
  exact h T ⟨pt.le,le_rfl⟩

theorem Pulse.stop (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (pt : 0 < T) {L : ℝ} (lp : P < L) :
    ∃ S : ℝ, ∃ ps : 0 < S, ∃ le : S ≤ T,
      Pulse (a.prefix le) h m pm k ps.le D δ R x₀ u₀ (prefixHistory le u) f ∧
      FirstStop T L P q k ps.le (prefixHistory le u) ∧
      ∀ t ∈ Icc 0 S, ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f t z = 0 := by
  obtain ⟨S,ps,le,w⟩ := first_stop pt k u q lp
  exact ⟨S,ps,le,r.prefix ps.le le,w,(r.prefix ps.le le).stop_support w⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
